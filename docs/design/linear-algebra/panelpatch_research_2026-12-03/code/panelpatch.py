"""PanelPatch: exact inverse panels and sparse hypothetical interventions.

The BranchWood backend is attributed in UPSTREAM.md. This extension uses
classical prime-field kernels. It validates the selected-block algorithm,
including its arithmetic saving over a loop of scalar inverse queries, but
does not implement the assumed asymptotically fast rectangular kernels.

No primality test is performed: the caller supplies a prime modulus. All
indices are zero based, and repeated row/column indices are meaningful.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable, Optional

from branchwood import BranchWood, Extension, Matrix, Micro, Version, invdet


def identity(n: int) -> Matrix:
    return [[int(i == j) for j in range(n)] for i in range(n)]


def unique(values: Iterable[int]) -> list[int]:
    return list(dict.fromkeys(values))


def rank_rref(a: Matrix, p: int) -> tuple[int, list[int], Matrix]:
    """Elementary row reduction, including rectangular and empty matrices."""
    if not a:
        return 0, [], []
    m, n = len(a), len(a[0])
    if any(len(row) != n for row in a):
        raise ValueError("ragged matrix")
    out = [[x % p for x in row] for row in a]
    pivots: list[int] = []
    for j in range(n):
        r = len(pivots)
        pivot = next((i for i in range(r, m) if out[i][j]), None)
        if pivot is None:
            continue
        out[r], out[pivot] = out[pivot], out[r]
        scale = pow(out[r][j], -1, p)
        out[r] = [x * scale % p for x in out[r]]
        for i in range(m):
            if i != r and out[i][j]:
                c = out[i][j]
                out[i] = [(x - c * y) % p for x, y in zip(out[i], out[r])]
        pivots.append(j)
        if len(pivots) == m:
            break
    return len(pivots), pivots, out


def null_vector_corank_one(a: Matrix, p: int) -> list[int]:
    """A nonzero right null vector of a square matrix of corank exactly one."""
    n = len(a)
    r, pivots, red = rank_rref(a, p)
    if r != n - 1:
        raise ValueError("corank-one matrix required")
    free = next(j for j in range(n) if j not in pivots)
    v = [0] * n
    v[free] = 1
    for i, j in enumerate(pivots):
        v[j] = -red[i][free] % p
    return v


def determinant_rank_adjugate(a: Matrix, p: int) -> tuple[int, int, Matrix, Optional[Matrix]]:
    """Return det, rank, adjugate, and inverse (or None).

    The corank-one branch uses one cofactor and left/right null vectors,
    avoiding a separate determinant for every cofactor. This elementary
    reference costs O(s^3) field operations for an s-by-s matrix. The paper
    replaces elimination/rank kernels by their fast counterparts.
    """
    s = len(a)
    if any(len(row) != s for row in a):
        raise ValueError("square matrix required")
    if not s:
        return 1, 0, [], []
    r = rank_rref(a, p)[0]
    if r == s:
        inverse, det = invdet(a, p)
        return det, r, [[det * x % p for x in row] for row in inverse], inverse
    if r <= s - 2:
        return 0, r, [[0] * s for _ in range(s)], None
    right = null_vector_corank_one(a, p)
    left = null_vector_corank_one([list(col) for col in zip(*a)], p)
    j = next(j for j, x in enumerate(right) if x)
    i = next(i for i, x in enumerate(left) if x)
    minor = [[a[u][v] for v in range(s) if v != j] for u in range(s) if u != i]
    minor_det = invdet(minor, p)[1] if minor else 1
    cofactor = ((-1) ** (i + j) * minor_det) % p
    gamma = cofactor * pow(right[j] * left[i] % p, -1, p) % p
    adj = [[gamma * x * y % p for y in left] for x in right]
    return 0, r, adj, None


@dataclass
class PatchCertificate:
    """Exact output for an additive patch, without creating a version.

    `gradient[l]` is the determinant derivative with respect to the l-th
    *listed* edit coefficient, so repetitions and zero edits are retained.
    An inverse panel exists only when the final patched matrix is nonsingular.
    """

    determinant: int
    rank: int
    kernel: Matrix
    kernel_rank: int
    kernel_adjugate: Matrix
    gradient: list[int]
    leave_one_out: list[int]
    inverse_panel: Optional[Matrix]
    edits: list[tuple[int, int, int]]


class PanelPatch(BranchWood):
    """BranchWood with batch panels and exact sparse-patch certificates."""

    def __init__(self, matrix: Matrix, p: int, b: int, B: int):
        super().__init__(matrix, p, b, B)
        self.last_trace: list[dict] = []

    @classmethod
    def from_certified_inverse(cls, inverse: Matrix, determinant: int,
                               p: int, b: int, B: int) -> PanelPatch:
        """Initialize from a caller-certified inverse and determinant.

        This method does not verify an unknown original matrix. The support
        sandbox uses it only for a displayed block-unitriangular matrix,
        whose inverse is proved algebraically, avoiding an unnecessary
        elimination. Arbitrary callers must supply a correct certificate.
        """
        n = len(inverse)
        if not n or any(len(row) != n for row in inverse):
            raise ValueError("nonempty square inverse required")
        if not (1 <= b <= B <= n and B % b == 0):
            raise ValueError("require 1 <= b | B <= n")
        if not determinant % p:
            raise ValueError("nonzero determinant required")
        result = cls.__new__(cls)
        result.n, result.p, result.b, result.B = n, p, b, B
        c = [[x % p for x in row] for row in inverse]
        d = determinant % p
        root = Version(None, 0, micro=Micro(None, 0, [], [], d), dense=c, primary=0)
        result.versions = [root]
        result.micro_marks = result.macro_marks = result.extensions = result.coefficients = 0
        result.max_descriptor_length = 0
        result.last_trace = []
        return result

    def _mm(self, a: Matrix, b: Matrix, r: int, h: int, c: int, stage: str) -> Matrix:
        if len(a) != r or any(len(row) != h for row in a):
            raise AssertionError((stage, "left shape"))
        if len(b) != h or any(len(row) != c for row in b):
            raise AssertionError((stage, "right shape"))
        self.last_trace.append({"stage": stage, "shape": [r, h, c],
                                "classical_products": r * h * c})
        if not r:
            return []
        if not c or not h:
            return [[0] * c for _ in range(r)]
        bt = list(zip(*b))
        return [[sum(x * y for x, y in zip(row, col)) % self.p for col in bt] for row in a]

    def _base_panel(self, micro: int, rows: list[int], cols: list[int], stage: str) -> Matrix:
        """A selected microcheckpoint panel; never gathers all n rows.

        The three callers request R x C, R x I, and J x C separately.
        In particular, no J x I product is recomputed for the already-stored
        small LDU factorization. A union of these *internal* sets would add
        a b x B x b multiplication and lose the claimed query bound.
        """
        a = self._micro(micro).base
        dense = self._dense(a)
        out = [[dense[i][j] for j in cols] for i in rows]
        blocks = self._blocks(micro, a)
        left = [[x for block in blocks for x in block.left[i]] for i in rows]
        right = [[row[j] for j in cols] for block in blocks for row in block.right]
        correction = self._mm(left, right, len(rows), len(right), len(cols), stage)
        return [[(x + y) % self.p for x, y in zip(row, delta)]
                for row, delta in zip(out, correction)]

    def _solve_many(self, chain: list[Extension], rhs: Matrix, columns: int) -> Matrix:
        """Apply the stored LDU inverse to many RHS, using classical kernels.

        This is O(h^2 k), not O(h^3), for h descriptor updates and k RHS.
        A theoretical fast implementation substitutes batched triangular
        solves. It uses the same immutable LDU data and selected panels.
        """
        h = len(chain)
        if len(rhs) != h or any(len(row) != columns for row in rhs):
            raise AssertionError("LDU right-hand-side shape")
        self.last_trace.append({"stage": "ldu_solve", "shape": [h, h, columns],
                                "classical_products": h * h * columns})
        z: Matrix = []
        for i, entry in enumerate(chain):
            z.append([(rhs[i][j] - sum(value * z[t][j]
                                      for t, value in enumerate(entry.lower))) % self.p
                      for j in range(columns)])
        reciprocals = [pow(entry.pivot, -1, self.p) for entry in chain]
        z = [[x * reciprocal % self.p for x in row]
             for row, reciprocal in zip(z, reciprocals)]
        for j in range(h - 1, -1, -1):
            for i, value in enumerate(chain[j].upper):
                z[i] = [(x - value * y) % self.p for x, y in zip(z[i], z[j])]
        return z

    def panel(self, version: int, rows: Iterable[int], cols: Iterable[int]) -> Matrix:
        """Return an arbitrary inverse panel, preserving order and repetitions.

        The panel query never invokes the scalar inverse query or the
        backend's full-height `_selected`/`_factors` methods. It does not
        mutate a historical matrix or create a version.
        """
        self._check_version(version)
        rows, cols = list(rows), list(cols)
        for i in rows:
            self._check_indices(i, 0)
        for j in cols:
            self._check_indices(0, j)
        self.last_trace = []
        if not rows or not cols:
            return [[] for _ in rows]
        node = self.versions[version]
        micro = node.primary
        assert micro is not None
        desc = None if version == micro else node.cache[micro]
        chain = self._chain(desc)
        out = self._base_panel(micro, rows, cols, "base_panel")
        if not chain:
            return out
        changes_i = [e.i for e in chain]
        changes_j = [e.j for e in chain]
        left = self._base_panel(micro, rows, changes_i, "base_left")
        right = self._base_panel(micro, changes_j, cols, "base_right")
        self.last_trace.append({"stage": "descriptor_scale", "shape": [len(rows), len(chain)],
                                "classical_products": len(rows) * len(chain)})
        left = [[x * e.delta % self.p for x, e in zip(row, chain)] for row in left]
        solved = self._solve_many(chain, right, len(cols))
        correction = self._mm(left, solved, len(rows), len(chain), len(cols), "residual_product")
        return [[(x - y) % self.p for x, y in zip(row, delta)]
                for row, delta in zip(out, correction)]

    def patch(self, version: int, edits: Iterable[tuple[int, int, int]],
              rows: Iterable[int] = (), cols: Iterable[int] = ()) -> PatchCertificate:
        """Return det/rank/derivatives and an optional final inverse panel.

        The final patch may be singular. All edits are simultaneous and may
        repeat coordinates. A requested panel is returned only when the
        final matrix is invertible; no update is committed to the arena.
        """
        self._check_version(version)
        edits = [(i, j, delta % self.p) for i, j, delta in edits]
        rows, cols = list(rows), list(cols)
        for i, j, _ in edits:
            self._check_indices(i, j)
        for i in rows:
            self._check_indices(i, 0)
        for j in cols:
            self._check_indices(0, j)
        s, p = len(edits), self.p
        ii, jj = [i for i, _, _ in edits], [j for _, j, _ in edits]
        values = [d for _, _, d in edits]
        # This union is of public patch/readout sets, not internal descriptors.
        public_rows, public_cols = unique(rows + jj), unique(cols + ii)
        full = self.panel(version, public_rows, public_cols)
        ri, cj = {i: k for k, i in enumerate(public_rows)}, {j: k for k, j in enumerate(public_cols)}

        def take(rs: list[int], cs: list[int]) -> Matrix:
            return [[full[ri[i]][cj[j]] for j in cs] for i in rs]

        g = take(jj, ii)
        h = [[(int(i == j) + g[i][j] * values[j]) % p for j in range(s)] for i in range(s)]
        det_h, rank_h, adj_h, inv_h = determinant_rank_adjugate(h, p)
        det_a = self.determinant(version)
        det_final = det_a * det_h % p
        adj_g = self._mm(adj_h, g, s, s, s, "adjugate_times_core")
        gradient = [det_a * adj_g[i][i] % p for i in range(s)]
        leave_one_out = [(det_final - d * g_i) % p for d, g_i in zip(values, gradient)]
        inverse_panel: Optional[Matrix] = None
        if inv_h is not None:
            base = take(rows, cols)
            left = [[x * d % p for x, d in zip(row, values)] for row in take(rows, ii)]
            right = take(jj, cols)
            solve = self._mm(inv_h, right, s, s, len(cols), "patch_solve")
            correction = self._mm(left, solve, len(rows), s, len(cols), "patch_correction")
            inverse_panel = [[(x - y) % p for x, y in zip(row, delta)]
                             for row, delta in zip(base, correction)]
        return PatchCertificate(det_final, self.n - s + rank_h, h, rank_h,
                                adj_h, gradient, leave_one_out, inverse_panel, edits)


class SupportSandbox:
    """Persistent local scenarios after one outer inverse-panel extraction.

    Let G = A^{-1}[J,I], with |I|=|J|=s. Local versions represent the
    square coefficient matrix Delta in A + E_I Delta E_J^T. The stored
    matrix is M(Delta) = [[I,-G],[Delta,I]]. Its inverse's upper-right
    block equals the updated core A(Delta)^{-1}[J,I]. G need not be
    invertible. Local scalar updates require nonsingular resulting M.

    The sandbox stores no references to mutable outer-version state. A
    support of size zero is represented with one zero padding coordinate.
    """

    def __init__(self, g: Matrix, p: int, base_determinant: int = 1,
                 b: int = 1, B: Optional[int] = None,
                 ambient_n: Optional[int] = None):
        self.s, self.p = len(g), p
        if any(len(row) != self.s for row in g):
            raise ValueError("square core required")
        self.width = max(1, self.s)
        self.g = [[x % p for x in row] for row in g]
        self.base_determinant = base_determinant % p
        if not self.base_determinant:
            raise ValueError("nonsingular ambient base required")
        t = self.width
        # Direct construction uses the certified lift itself as its ambient
        # system unless the caller supplies a frozen ambient dimension.
        # from_index and subsandbox always propagate the actual dimension.
        self.ambient_n = 2 * t if ambient_n is None else ambient_n
        if not isinstance(self.ambient_n, int) or self.ambient_n < 0:
            raise ValueError("nonnegative ambient dimension required")
        padded_g = self.g if self.s else [[0]]
        inverse = identity(2 * t)
        for i in range(t):
            for j in range(t):
                inverse[i][t + j] = padded_g[i][j]
        if B is None:
            B = b * max(1, min(4, 2 * t // b))
        self.engine = PanelPatch.from_certified_inverse(inverse, 1, p, b, B)

    @classmethod
    def from_index(cls, index: PanelPatch, version: int, patch_rows: Iterable[int],
                   patch_cols: Optional[Iterable[int]] = None,
                   b: int = 1, B: Optional[int] = None) -> SupportSandbox:
        ii = list(patch_rows)
        jj = list(ii if patch_cols is None else patch_cols)
        if len(ii) != len(jj):
            raise ValueError("equally sized row and column supports required")
        g = index.panel(version, jj, ii)
        return cls(g, index.p, index.determinant(version), b, B, index.n)

    def update(self, parent: int, i: int, j: int, delta: int) -> int:
        if not (0 <= i < self.s and 0 <= j < self.s):
            raise IndexError("support coefficient coordinate")
        return self.engine.update(parent, self.width + i, j, delta)

    def determinant_ratio(self, version: int) -> int:
        return self.engine.determinant(version)

    def determinant(self, version: int) -> int:
        return self.base_determinant * self.determinant_ratio(version) % self.p

    def entry(self, version: int, i: int, j: int) -> int:
        """Read one entry of the current ambient inverse response on J x I."""
        if not (0 <= i < self.s and 0 <= j < self.s):
            raise IndexError("core response coordinate")
        return self.engine.query(version, i, self.width + j)

    def response(self, version: int, rows: Optional[Iterable[int]] = None,
                 cols: Optional[Iterable[int]] = None) -> Matrix:
        rows = list(range(self.s) if rows is None else rows)
        cols = list(range(self.s) if cols is None else cols)
        if any(not 0 <= i < self.s for i in rows + cols):
            raise IndexError("core response coordinate")
        return self.engine.panel(version, rows, [self.width + j for j in cols])

    def patch_lift(self, version: int, edits: Iterable[tuple[int, int, int]]) -> PatchCertificate:
        """Return a hypothetical certificate for the lifted matrix M itself.

        The certificate's inverse panel is M^{-1}'s upper-right response
        block. Its listed edit indices are translated lifted coordinates.
        Use `patch` for the corresponding ambient determinant and rank.
        """
        local = list(edits)
        if any(not (0 <= i < self.s and 0 <= j < self.s) for i, j, _ in local):
            raise IndexError("support coefficient coordinate")
        return self.engine.patch(version, [(self.width + i, j, d) for i, j, d in local],
                                 range(self.s), range(self.width, self.width + self.s))

    def patch(self, version: int, edits: Iterable[tuple[int, int, int]]) -> PatchCertificate:
        """Return an AMBIENT certificate for hypothetical local increments.

        Determinant, rank, all coefficient derivatives, and leave-one-out
        values refer to the original ambient matrix with its current and
        proposed local corrections. Edit indices and derivative slots refer
        to Delta's local coordinates. The returned inverse panel is the
        ambient response on J x I. The small kernel/adjugate are unchanged
        by translating from the lift, since the determinant ratio is equal.
        """
        local = [(i, j, d % self.p) for i, j, d in edits]
        cert = self.patch_lift(version, local)
        scale, p = self.base_determinant, self.p
        return PatchCertificate(
            scale * cert.determinant % p,
            self.ambient_n - self.engine.n + cert.rank,
            cert.kernel, cert.kernel_rank, cert.kernel_adjugate,
            [scale * x % p for x in cert.gradient],
            [scale * x % p for x in cert.leave_one_out],
            cert.inverse_panel, local)

    def subsandbox(self, version: int, support: Iterable[int],
                   b: int = 1, B: Optional[int] = None) -> SupportSandbox:
        """Freeze selected local coordinates at this local historical state.

        The new sandbox shares no mutable state with its parent and keeps
        the original ambient dimension and the current ambient determinant.
        For principal supports it selects a smaller coordinate region; for
        generalized I,J supports it selects corresponding sublists of both.
        """
        support = list(support)
        g = self.response(version, support, support)
        return SupportSandbox(g, self.p, self.determinant(version), b, B, self.ambient_n)
