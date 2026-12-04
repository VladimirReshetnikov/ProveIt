"""SchurPatch: exact persistent local changes to a tree precision matrix.

Reference implementation accompanying the research paper. Python >= 3.10;
standard library only. Exact Fraction arithmetic is the default. The optional
float mode is an experimental arithmetic-operation benchmark, not a certified
numerical solver. All version-dependent storage is immutable.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import isfinite
from typing import Iterable, Sequence

Number = Fraction | float


class NotPositiveDefinite(ValueError):
    """The baseline or proposed complete atomic update is not positive definite."""


@dataclass
class Work:
    """Optional deterministic structural counters; no timing interpretation."""

    lca_calls: int = 0
    binary_steps: int = 0
    core_reads: int = 0
    expanded_cells: int = 0
    updated_cells: int = 0
    retained_cells: int = 0


def _bisect(values: Sequence[int], key: int, work: Work | None = None) -> int:
    lo, hi = 0, len(values)
    while lo < hi:
        if work is not None:
            work.binary_steps += 1
        mid = (lo + hi) // 2
        if values[mid] < key:
            lo = mid + 1
        else:
            hi = mid
    return lo


def _unique_sorted(values: Iterable[int], key=None) -> list[int]:
    result: list[int] = []
    for value in sorted(values, key=key):
        if not result or value != result[-1]:
            result.append(value)
    return result


def _small_det(a: Sequence[Sequence[Number]]) -> Number:
    if len(a) == 1:
        return a[0][0]
    return a[0][0] * a[1][1] - a[0][1] * a[1][0]


def _small_inverse(a: Sequence[Sequence[Number]]) -> tuple[tuple[Number, ...], ...]:
    det = _small_det(a)
    if det == 0:
        raise NotPositiveDefinite("singular local matrix")
    if len(a) == 1:
        return ((1 / det,),)
    return ((a[1][1] / det, -a[0][1] / det),
            (-a[1][0] / det, a[0][0] / det))


class TreePrecision:
    """Immutable baseline SPD matrix with exactly a tree as off-diagonal graph.

    ``edges`` contains (u, v, A0[u,v]), with a nonzero value, once per edge.
    ``diagonal`` contains A0[i,i]. Root choice does not change query values.
    Preprocessing: O(n log(n+1)) words/combinatorial work and O(n) arithmetic.
    The internal arrays become tuples after construction. Treat the object as
    read-only, as with a database's immutable schema; snapshots never modify it.
    """

    def __init__(self, diagonal: Sequence, edges: Iterable[tuple],
                 root: int = 0, *, exact: bool = True):
        self.exact = exact
        self.n = len(diagonal)
        if self.n < 1 or not isinstance(root, int) or not 0 <= root < self.n:
            raise ValueError("nonempty matrix and valid root required")
        self.root = root
        self.zero = Fraction(0) if exact else 0.0
        self.one = Fraction(1) if exact else 1.0
        self.diagonal = tuple(self.number(x) for x in diagonal)
        es = tuple((u, v, self.number(w)) for u, v, w in edges)
        if len(es) != self.n - 1:
            raise ValueError("a tree has n-1 edges")
        adjacency: list[list[tuple[int, Number]]] = [[] for _ in range(self.n)]
        for u, v, w in es:
            self.check_vertex(u)
            self.check_vertex(v)
            if u == v or w == 0:
                raise ValueError("tree edges must join distinct vertices and be nonzero")
            adjacency[u].append((v, w))
            adjacency[v].append((u, w))
        parent = [-1] * self.n
        edge_to_parent = [self.zero] * self.n
        depth = [0] * self.n
        children: list[list[int]] = [[] for _ in range(self.n)]
        order = [root]
        parent[root] = root
        for v in order:
            for u, w in adjacency[v]:
                if u == parent[v]:
                    continue
                if parent[u] != -1:
                    raise ValueError("edges contain a cycle or duplicate")
                parent[u] = v
                depth[u] = depth[v] + 1
                edge_to_parent[u] = w
                children[v].append(u)
                order.append(u)
        if len(order) != self.n:
            raise ValueError("tree is disconnected")

        # Leaf elimination / conditional Gaussian factorization.
        pivot = list(self.diagonal)
        for v in reversed(order):
            for c in children[v]:
                pivot[v] -= edge_to_parent[c] ** 2 / pivot[c]
            if pivot[v] <= 0:
                raise NotPositiveDefinite("nonpositive baseline elimination pivot")
        product = [self.one] * self.n
        variance = [self.zero] * self.n
        variance[root] = self.one / pivot[root]
        determinant = self.one
        for v in order:
            determinant *= pivot[v]
            if v != root:
                t = -edge_to_parent[v] / pivot[v]
                product[v] = product[parent[v]] * t
                variance[v] = self.one / pivot[v] + t * t * variance[parent[v]]

        # Iterative Euler tour; sparse-table RMQ gives worst-case O(1) LCA.
        tin = [0] * self.n
        tout = [0] * self.n
        first = [-1] * self.n
        euler: list[int] = []
        timer = 0
        stack = [(root, 0)]
        tin[root] = timer
        timer += 1
        first[root] = 0
        euler.append(root)
        while stack:
            v, i = stack[-1]
            if i == len(children[v]):
                tout[v] = timer
                stack.pop()
                if stack:
                    euler.append(stack[-1][0])
                continue
            stack[-1] = (v, i + 1)
            c = children[v][i]
            tin[c] = timer
            timer += 1
            first[c] = len(euler)
            euler.append(c)
            stack.append((c, 0))
        rmq: list[tuple[int, ...]] = [tuple(euler)]
        width = 2
        while width <= len(euler):
            half = width // 2
            old = rmq[-1]
            row = tuple(old[i] if depth[old[i]] <= depth[old[i + half]]
                        else old[i + half] for i in range(len(euler) - width + 1))
            rmq.append(row)
            width *= 2
        self.parent = tuple(parent)
        self.edge_to_parent = tuple(edge_to_parent)
        self.depth = tuple(depth)
        self.tin = tuple(tin)
        self.tout = tuple(tout)
        self.first = tuple(first)
        self.rmq = tuple(rmq)
        self.product = tuple(product)
        self.variance = tuple(variance)
        self.pivots = tuple(pivot)
        self.determinant = determinant

    def number(self, value) -> Number:
        result = Fraction(value) if self.exact else float(value)
        if not self.exact and not isfinite(result):
            raise ValueError("finite numbers required")
        return result

    def check_vertex(self, v: int) -> None:
        if not isinstance(v, int) or not 0 <= v < self.n:
            raise IndexError(v)

    def ancestor(self, u: int, v: int) -> bool:
        return self.tin[u] <= self.tin[v] < self.tout[u]

    def lca(self, u: int, v: int, work: Work | None = None) -> int:
        if work is not None:
            work.lca_calls += 1
        a, b = self.first[u], self.first[v]
        if a > b:
            a, b = b, a
        level = (b - a + 1).bit_length() - 1
        x = self.rmq[level][a]
        y = self.rmq[level][b - (1 << level) + 1]
        return x if self.depth[x] <= self.depth[y] else y

    def covariance(self, u: int, v: int, work: Work | None = None) -> Number:
        """A0^{-1}[u,v], in O(1) exact arithmetic."""
        a = self.lca(u, v, work)
        return (self.product[u] / self.product[a]) * (
            self.product[v] / self.product[a]) * self.variance[a]

    def entry(self, u: int, v: int) -> Number:
        if u == v:
            return self.diagonal[u]
        if self.parent[u] == v:
            return self.edge_to_parent[u]
        if self.parent[v] == u:
            return self.edge_to_parent[v]
        return self.zero

    def closure(self, vertices: Iterable[int]) -> tuple[int, ...]:
        pins = _unique_sorted([self.root, *vertices], key=self.tin.__getitem__)
        extra = [self.lca(pins[i - 1], pins[i]) for i in range(1, len(pins))]
        return tuple(_unique_sorted([*pins, *extra], key=self.tin.__getitem__))

    def empty(self) -> Version:
        core = (self.root,)
        return Version(self, (), core, (self.tin[self.root],), (-1,),
                       ((self.covariance(self.root, self.root),),), self.determinant)


@dataclass(frozen=True)
class Version:
    """One fully persistent version. Use methods to construct new versions.

    changes: sorted (row, column, deviation), with row <= column and no zeros.
    K: the current inverse restricted to core, NOT a principal inverse of A.
    All operation bounds count arithmetic and word/index operations.
    """

    tree: TreePrecision
    changes: tuple[tuple[int, int, Number], ...]
    core: tuple[int, ...]
    tins: tuple[int, ...]
    parents: tuple[int, ...]
    K: tuple[tuple[Number, ...], ...]
    determinant: Number

    @property
    def k(self) -> int:
        return len(self.changes)

    @property
    def core_size(self) -> int:
        return len(self.core)

    def fork(self) -> Version:
        return self

    def _slot(self, v: int, work: Work | None = None) -> int:
        return _bisect(self.tins, self.tree.tin[v], work)

    def attachment(self, x: int, work: Work | None = None) -> tuple[tuple[int, Number], ...]:
        """Nonzero boundary coefficients (core slot, coefficient), at most two."""
        t = self.tree
        t.check_vertex(x)
        pos = self._slot(x, work)
        if pos < len(self.core) and self.core[pos] == x:
            return ((pos, t.one),)
        before = self.core[pos - 1]  # root is the first core vertex
        p = t.lca(x, before, work)
        if pos < len(self.core):
            other = t.lca(x, self.core[pos], work)
            if t.depth[other] > t.depth[p]:
                p = other
        where = self._slot(p, work)
        if where < len(self.core) and self.core[where] == p:
            a = self.core[where]
            alpha = t.covariance(x, a, work) / t.covariance(a, a, work)
            return ((where, alpha),) if alpha != 0 else ()
        bslot = where
        aslot = self.parents[bslot]
        a, b = self.core[aslot], self.core[bslot]
        gaa = t.covariance(a, a, work)
        gab = t.covariance(a, b, work)
        gbb = t.covariance(b, b, work)
        gxa = t.covariance(x, a, work)
        gxb = t.covariance(x, b, work)
        den = gaa * gbb - gab * gab
        ha = (gxa * gbb - gxb * gab) / den
        hb = (gxb * gaa - gxa * gab) / den
        return tuple((i, w) for i, w in ((aslot, ha), (bslot, hb)) if w != 0)

    def _correction(self, hx, hy, work: Work | None = None) -> Number:
        ans = self.tree.zero
        for i, a in hx:
            for j, b in hy:
                if work is not None:
                    work.core_reads += 1
                ans += a * b * (self.K[i][j] - self.tree.covariance(
                    self.core[i], self.core[j], work))
        return ans

    def covariance(self, x: int, y: int, work: Work | None = None) -> Number:
        """Current A^{-1}[x,y]: O(log(k+2)), at most four core reads."""
        hx, hy = self.attachment(x, work), self.attachment(y, work)
        return self.tree.covariance(x, y, work) + self._correction(hx, hy, work)

    @staticmethod
    def _difference(hx, hy):
        # Length at most four; avoid a hash-table assumption in the theorem.
        pairs = sorted([*hx, *((i, -w) for i, w in hy)], key=lambda z: z[0])
        out: list[tuple[int, Number]] = []
        for i, w in pairs:
            if out and out[-1][0] == i:
                old = out.pop()[1]
                w += old
            out.append((i, w))
        return tuple((i, w) for i, w in out if w != 0)

    def contrast(self, x: int, y: int, work: Work | None = None) -> Number:
        """(e_x-e_y)^T A^{-1}(e_x-e_y), at most sixteen core reads."""
        hx, hy = self.attachment(x, work), self.attachment(y, work)
        h = self._difference(hx, hy)
        t = self.tree
        base = t.covariance(x, x, work) + t.covariance(y, y, work)
        base -= 2 * t.covariance(x, y, work)
        return base + self._correction(h, h, work)

    def bilinear_contrast(self, a: int, b: int, s: int, t: int,
                          work: Work | None = None) -> Number:
        """(e_a-e_b)^T A^{-1}(e_s-e_t), using at most sixteen core reads."""
        h1 = self._difference(self.attachment(a, work), self.attachment(b, work))
        h2 = self._difference(self.attachment(s, work), self.attachment(t, work))
        base = self.tree.covariance(a, s, work) - self.tree.covariance(a, t, work)
        base -= self.tree.covariance(b, s, work) - self.tree.covariance(b, t, work)
        return base + self._correction(h1, h2, work)

    def entry(self, u: int, v: int) -> Number:
        self.tree.check_vertex(u)
        self.tree.check_vertex(v)
        if u > v:
            u, v = v, u
        lo, hi = 0, len(self.changes)
        while lo < hi:
            mid = (lo + hi) // 2
            if self.changes[mid][:2] < (u, v):
                lo = mid + 1
            else:
                hi = mid
        value = self.tree.entry(u, v)
        if lo < len(self.changes) and self.changes[lo][:2] == (u, v):
            value += self.changes[lo][2]
        return value

    def with_entry(self, u: int, v: int, value, work: Work | None = None) -> Version:
        delta = self.tree.number(value) - self.entry(u, v)
        if u == v:
            return self.add_block((u,), ((delta,),), work)
        z = self.tree.zero
        return self.add_block((u, v), ((z, delta), (delta, z)), work)

    def restore_entry(self, u: int, v: int, work: Work | None = None) -> Version:
        return self.with_entry(u, v, self.tree.entry(u, v), work)

    def add_block(self, vertices: Sequence[int], delta: Sequence[Sequence],
                  work: Work | None = None) -> Version:
        """Atomically add a symmetric block on one or two distinct vertices.

        Reject a non-SPD final matrix before creating the new version. The
        update uses no inverse of delta, so rank-one/singular blocks are valid.
        Worst-case O((k+1)^2) operations and new cells, no history dependence.
        """
        t = self.tree
        us = tuple(vertices)
        p = len(us)
        if p not in (1, 2) or (p == 2 and us[0] == us[1]):
            raise ValueError("one or two distinct vertices required")
        for u in us:
            t.check_vertex(u)
        if len(delta) != p or any(len(row) != p for row in delta):
            raise ValueError("wrong block dimensions")
        d = tuple(tuple(t.number(a) for a in row) for row in delta)
        if any(d[i][j] != d[j][i] for i in range(p) for j in range(p)):
            raise ValueError("block must be symmetric")
        if all(a == 0 for row in d for a in row):
            return self

        # The final SPD test is exactly the small Schur-complement test.
        q = tuple(tuple(self.covariance(u, v) for v in us) for u in us)
        qi = _small_inverse(q)
        schur = tuple(tuple(qi[i][j] + d[i][j] for j in range(p)) for i in range(p))
        if schur[0][0] <= 0 or _small_det(schur) <= 0:
            raise NotPositiveDefinite("atomic update would destroy positive definiteness")

        # Compute exact CURRENT entry deviations, dropping cancellations.
        edits: list[tuple[int, int, Number]] = []
        for i in range(p):
            for j in range(i, p):
                if d[i][j] != 0:
                    a, b = min(us[i], us[j]), max(us[i], us[j])
                    edits.append((a, b, self.entry(a, b) + d[i][j] - t.entry(a, b)))
        edits.sort(key=lambda e: e[:2])
        changes = [old for old in self.changes if all(old[:2] != e[:2] for e in edits)]
        changes += [e for e in edits if e[2] != 0]
        changes.sort(key=lambda e: e[:2])
        new_changes = tuple(changes)

        # Expand into the LCA closure of old core plus the update coordinates.
        expanded = t.closure([*self.core, *us])
        slots = [self._slot(v) for v in expanded]
        old_slot = [i if i < len(self.core) and self.core[i] == v else -1
                    for v, i in zip(expanded, slots)]
        new_h = [self.attachment(v) if i == -1 else None
                 for v, i in zip(expanded, old_slot)]
        m = len(expanded)
        ke = [[t.zero] * m for _ in range(m)]
        for i, v in enumerate(expanded):
            for j in range(i + 1):
                w = expanded[j]
                oi, oj = old_slot[i], old_slot[j]
                if oi != -1 and oj != -1:
                    value = self.K[oi][oj]
                else:
                    hi = ((oi, t.one),) if oi != -1 else new_h[i]
                    hj = ((oj, t.one),) if oj != -1 else new_h[j]
                    value = t.covariance(v, w) + self._correction(hi, hj)
                ke[i][j] = ke[j][i] = value
        if work is not None:
            work.expanded_cells += m * m

        expanded_tins = tuple(t.tin[v] for v in expanded)
        index = [_bisect(expanded_tins, t.tin[u]) for u in us]
        # W = (I + delta Q)^{-1} delta. Constant dimension, no delta inverse.
        bmat = tuple(tuple((t.one if i == j else t.zero) + sum(
            (d[i][a] * q[a][j] for a in range(p)), t.zero)
            for j in range(p)) for i in range(p))
        binv = _small_inverse(bmat)
        wmat = tuple(tuple(sum((binv[i][a] * d[a][j] for a in range(p)), t.zero)
                           for j in range(p)) for i in range(p))
        z = [[ke[i][a] for a in index] for i in range(m)]
        changed = [[t.zero] * m for _ in range(m)]
        for i in range(m):
            for j in range(i + 1):
                correction = sum((z[i][a] * wmat[a][b] * z[j][b]
                                  for a in range(p) for b in range(p)), t.zero)
                changed[i][j] = changed[j][i] = ke[i][j] - correction
        if work is not None:
            work.updated_cells += m * m

        # Shrink by PRINCIPAL SUBMATRIX restriction of the inverse.
        active = [v for i, j, _ in new_changes for v in (i, j)]
        core = t.closure(active)
        keep = [_bisect(expanded_tins, t.tin[v]) for v in core]
        kfinal = tuple(tuple(changed[i][j] for j in keep) for i in keep)
        tins = tuple(t.tin[v] for v in core)
        parents: list[int] = []
        stack: list[int] = []
        for i, v in enumerate(core):
            while stack and not t.ancestor(core[stack[-1]], v):
                stack.pop()
            parents.append(stack[-1] if stack else -1)
            stack.append(i)
        if work is not None:
            work.retained_cells += len(core) ** 2
        return Version(t, new_changes, core, tins, tuple(parents), kfinal,
                       self.determinant * _small_det(bmat))

    def dense_matrix(self) -> list[list[Number]]:
        """O(n^2) diagnostic/materialization; deliberately outside fast API."""
        matrix = [[self.tree.entry(i, j) for j in range(self.tree.n)]
                  for i in range(self.tree.n)]
        for i, j, deviation in self.changes:
            matrix[i][j] += deviation
            if i != j:
                matrix[j][i] += deviation
        return matrix


@dataclass(frozen=True)
class ElectricalVersion:
    """Connected nonnegative-conductance network based on an immutable tree.

    Anchoring A=L+e_root e_root^T makes it SPD, and det(A) is the weighted
    spanning-tree enumerator. Effective resistances are covariance contrasts.
    """

    index: Version

    @classmethod
    def from_tree(cls, n: int, edges: Iterable[tuple], root: int = 0,
                  *, exact: bool = True) -> ElectricalVersion:
        if not isinstance(n, int) or n < 1 or not isinstance(root, int) or not 0 <= root < n:
            raise ValueError("positive integer size and valid integer root required")
        number = Fraction if exact else float
        zero, one = number(0), number(1)
        diagonal = [zero] * n
        off = []
        for u, v, conductance in edges:
            if any(not isinstance(x, int) or not 0 <= x < n for x in (u, v)):
                raise IndexError("edge endpoints must be integer vertex IDs")
            c = number(conductance)
            if (not exact and not isfinite(c)) or c <= 0:
                raise ValueError("baseline tree conductances must be positive")
            diagonal[u] += c
            diagonal[v] += c
            off.append((u, v, -c))
        diagonal[root] += one
        return cls(TreePrecision(diagonal, off, root, exact=exact).empty())

    def fork(self) -> ElectricalVersion:
        return self

    def conductance(self, u: int, v: int) -> Number:
        if u == v:
            raise ValueError("self-loops are outside this interface")
        return -self.index.entry(u, v)

    def with_conductance(self, u: int, v: int, value,
                         work: Work | None = None) -> ElectricalVersion:
        if u == v:
            raise ValueError("distinct endpoints required")
        c = self.index.tree.number(value)
        if c < 0:
            raise ValueError("conductance cannot be negative")
        delta = c - self.conductance(u, v)
        result = self.index.add_block((u, v), ((delta, -delta), (-delta, delta)), work)
        return self if result is self.index else ElectricalVersion(result)

    def restore_edge(self, u: int, v: int, work: Work | None = None) -> ElectricalVersion:
        return self.with_conductance(u, v, -self.index.tree.entry(u, v), work)

    def resistance(self, u: int, v: int, work: Work | None = None) -> Number:
        return self.index.contrast(u, v, work)

    def transfer(self, a: int, b: int, s: int, t: int,
                 work: Work | None = None) -> Number:
        return self.index.bilinear_contrast(a, b, s, t, work)

    def edge_current(self, a: int, b: int, s: int, t: int) -> Number:
        return self.conductance(a, b) * self.transfer(a, b, s, t)

    @property
    def spanning_tree_weight(self) -> Number:
        return self.index.determinant

    def hypothetical_resistance(self, x: int, y: int, u: int, v: int, value) -> Number:
        """Exact R_xy after one proposed conductance assignment, without a version."""
        c = self.index.tree.number(value)
        if c < 0:
            raise ValueError("conductance cannot be negative")
        delta = c - self.conductance(u, v)
        den = 1 + delta * self.resistance(u, v)
        if den <= 0:
            raise NotPositiveDefinite("proposed network is disconnected")
        z = self.transfer(x, y, u, v)
        return self.resistance(x, y) - delta * z * z / den
