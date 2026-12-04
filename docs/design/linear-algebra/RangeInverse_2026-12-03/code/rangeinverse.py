"""RangeInverse: fully persistent rectangle additions and inverse responses.

This is an exact, executable reference model over the prime field F_p,
with p >= 17.  The supplied DenseInverseBackend uses O(n^2) field operations
per nonzero entry update.  It does NOT implement the paper's imported fast
matrix-inverse backend or establish its asymptotic running time.

The adapter itself uses at most four inverse-panel reads and eight safe
entry updates for one rectangle addition.  All intervals are half-open.
Roots and public versions are immutable.  Counters are observational only.
Python 3.10+; standard library only.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Protocol, Sequence


Matrix = tuple[tuple[int, ...], ...]


class SingularMatrixError(ValueError):
    """An initialization or requested endpoint is singular."""


def _is_prime(p: int) -> bool:
    if not isinstance(p, int) or isinstance(p, bool) or p < 2:
        return False
    if p == 2:
        return True
    if p % 2 == 0:
        return False
    divisor = 3
    while divisor * divisor <= p:
        if p % divisor == 0:
            return False
        divisor += 2
    return True


def _freeze_square(matrix: Sequence[Sequence[int]], p: int) -> Matrix:
    if not matrix:
        raise ValueError("A matrix must have positive order.")
    n = len(matrix)
    if any(len(row) != n for row in matrix):
        raise ValueError("A matrix must be square.")
    if any(not isinstance(x, int) for row in matrix for x in row):
        raise TypeError("Matrix entries must be integers representing F_p.")
    return tuple(tuple(x % p for x in row) for row in matrix)


def _inverse_and_det(matrix: Matrix, p: int) -> tuple[Matrix, int]:
    """Initialization only; backend updates use Sherman--Morrison."""
    n = len(matrix)
    work = [list(row) + [int(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    determinant = 1
    for column in range(n):
        pivot = next((r for r in range(column, n)
                      if work[r][column] % p), None)
        if pivot is None:
            raise SingularMatrixError("Matrix is singular over F_p.")
        if pivot != column:
            work[column], work[pivot] = work[pivot], work[column]
            determinant = -determinant
        pivot_value = work[column][column] % p
        determinant = determinant * pivot_value % p
        scale = pow(pivot_value, -1, p)
        work[column] = [x * scale % p for x in work[column]]
        for r in range(n):
            if r == column:
                continue
            multiplier = work[r][column] % p
            if multiplier:
                work[r] = [(x - multiplier * y) % p
                           for x, y in zip(work[r], work[column])]
    return tuple(tuple(row[n:]) for row in work), determinant % p


@dataclass
class BackendCounters:
    initializations: int = 0
    inverse_reads: int = 0
    determinant_reads: int = 0
    entry_update_calls: int = 0
    entry_updates: int = 0
    singular_entry_rejections: int = 0
    inverse_cells_recomputed: int = 0


@dataclass(frozen=True, slots=True, eq=False)
class DenseRoot:
    matrix: Matrix
    inverse: Matrix
    determinant_value: int


class PersistentInverseBackend(Protocol):
    """Required backend interface.

    entry_update adds delta to ONE entry, preserving its old root, and
    requires both endpoint matrices to be nonsingular.  This prototype
    restricts coefficients to prime fields; the algebraic adapter is more
    general.  Backends must not retain mutable matrix aliases in roots.
    """

    p: int

    def initialize(self, matrix: Sequence[Sequence[int]]) -> Any: ...

    def entry_update(self, root: Any, i: int, j: int, delta: int) -> Any: ...

    def inverse_entry(self, root: Any, i: int, j: int) -> int: ...

    def determinant(self, root: Any) -> int: ...


class DenseInverseBackend:
    """Exact persistent reference backend, O(n^2) per entry addition.

    The inverse is eagerly materialized.  Initialization costs O(n^3).
    Every successful nonzero update allocates a new immutable inverse;
    matrix rows that did not change may be shared safely.
    """

    def __init__(self, p: int = 101):
        if not _is_prime(p):
            raise ValueError("p must be prime.")
        self.p = p
        self.counters = BackendCounters()

    def initialize(self, matrix: Sequence[Sequence[int]]) -> DenseRoot:
        frozen = _freeze_square(matrix, self.p)
        inverse, determinant = _inverse_and_det(frozen, self.p)
        self.counters.initializations += 1
        return DenseRoot(frozen, inverse, determinant)

    def entry_update(self, root: DenseRoot, i: int, j: int,
                     delta: int) -> DenseRoot:
        self.counters.entry_update_calls += 1
        n = len(root.matrix)
        if not (0 <= i < n and 0 <= j < n):
            raise IndexError("Entry index is outside the matrix.")
        p = self.p
        delta %= p
        if not delta:
            return root
        denominator = (1 + delta * root.inverse[j][i]) % p
        if not denominator:
            self.counters.singular_entry_rejections += 1
            raise SingularMatrixError("Entry addition has a singular endpoint.")
        factor = delta * pow(denominator, -1, p) % p
        inverse = tuple(
            tuple((root.inverse[r][c]
                   - factor * root.inverse[r][i] * root.inverse[j][c]) % p
                  for c in range(n))
            for r in range(n)
        )
        new_row = list(root.matrix[i])
        new_row[j] = (new_row[j] + delta) % p
        matrix = (root.matrix[:i] + (tuple(new_row),)
                  + root.matrix[i + 1:])
        self.counters.entry_updates += 1
        self.counters.inverse_cells_recomputed += n * n
        return DenseRoot(matrix, inverse,
                         root.determinant_value * denominator % p)

    def inverse_entry(self, root: DenseRoot, i: int, j: int) -> int:
        self.counters.inverse_reads += 1
        return root.inverse[i][j]

    def determinant(self, root: DenseRoot) -> int:
        self.counters.determinant_reads += 1
        return root.determinant_value


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    """A public endpoint; intermediate backend roots are not published."""

    _root: Any = field(repr=False)
    _owner: object = field(repr=False)


@dataclass
class AdapterCounters:
    rectangle_update_calls: int = 0
    nontrivial_rectangle_updates: int = 0
    no_op_updates: int = 0
    singular_endpoint_rejections: int = 0
    response_queries: int = 0
    update_panel_reads: int = 0
    response_panel_reads: int = 0
    candidate_values_tested: int = 0
    small_determinants_tested: int = 0
    safe_backend_updates: int = 0
    hypothetical_queries: int = 0


@dataclass(frozen=True, slots=True)
class RouteInfo:
    parameter: int
    changes: tuple[tuple[int, int, int], ...]
    candidates_tested: int
    determinant_tests: int
    inverse_panel_reads: int
    backend_updates: int


@dataclass(frozen=True, slots=True)
class WhatIfResult:
    """Read-only result for simultaneous hypothetical rectangle additions."""

    nonsingular: bool
    determinant: int
    determinant_ratio: int
    response: int | None
    active_rectangles: int


class RangeInverse:
    """Rectangle additions to A and rectangular sums of A^{-1}.

    We maintain B = D A D^T, where D takes first differences.  A rectangle
    addition becomes at most four entry changes.  A finite-field detour
    makes those changes safe even when naive intermediate matrices would
    be singular.  Returned versions may be forked in any order.
    """

    def __init__(self, matrix: Sequence[Sequence[int]], p: int = 101,
                 backend: PersistentInverseBackend | None = None):
        if p < 17 or not _is_prime(p):
            raise ValueError("RangeInverse requires a prime p >= 17.")
        frozen = _freeze_square(matrix, p)
        self.p = p
        self.n = len(frozen)
        self.backend = backend if backend is not None else DenseInverseBackend(p)
        if self.backend.p != p:
            raise ValueError("Adapter and backend fields must agree.")
        self._owner = object()
        self.counters = AdapterCounters()
        self.last_route: RouteInfo | None = None
        transformed = tuple(
            tuple((frozen[i][j]
                   - (frozen[i - 1][j] if i else 0)
                   - (frozen[i][j - 1] if j else 0)
                   + (frozen[i - 1][j - 1] if i and j else 0)) % p
                  for j in range(self.n))
            for i in range(self.n)
        )
        self.initial = Version(self.backend.initialize(transformed), self._owner)

    def _check_version(self, version: Version) -> None:
        if not isinstance(version, Version) or version._owner is not self._owner:
            raise ValueError("Version does not belong to this RangeInverse.")

    def _boundary(self, left: int, right: int) -> tuple[tuple[int, int], ...]:
        if (not isinstance(left, int) or not isinstance(right, int)
                or not 0 <= left <= right <= self.n):
            raise ValueError("Expected half-open bounds 0 <= left <= right <= n.")
        if left == right:
            return ()
        if right == self.n:
            return ((left, 1),)
        return ((left, 1), (right, -1))

    def inverse_sum(self, version: Version, row_left: int, row_right: int,
                    col_left: int, col_right: int) -> int:
        """Sum (A^{-1})[i,j] over the requested half-open rectangle."""
        self._check_version(version)
        rows = self._boundary(row_left, row_right)
        columns = self._boundary(col_left, col_right)
        self.counters.response_queries += 1
        result = 0
        for i, ri in rows:
            for j, cj in columns:
                result += ri * cj * self.backend.inverse_entry(version._root, i, j)
                self.counters.response_panel_reads += 1
        return result % self.p

    def inverse_entry(self, version: Version, i: int, j: int) -> int:
        """Read one A^{-1} entry, using at most four backend reads."""
        if not (isinstance(i, int) and isinstance(j, int)
                and 0 <= i < self.n and 0 <= j < self.n):
            raise IndexError("Entry index is outside the matrix.")
        return self.inverse_sum(version, i, i + 1, j, j + 1)

    def determinant(self, version: Version) -> int:
        self._check_version(version)
        return self.backend.determinant(version._root)

    def rectangle_add(self, version: Version, row_left: int, row_right: int,
                      col_left: int, col_right: int, delta: int) -> Version:
        """Add delta to one rectangle; reject singular final matrices.

        The rejection check and all route selection occur before any
        backend update.  Empty rectangles and delta=0 in F_p return the
        SAME public version object.  A failed update preserves all roots.
        """
        self._check_version(version)
        rows = self._boundary(row_left, row_right)
        columns = self._boundary(col_left, col_right)
        if not isinstance(delta, int):
            raise TypeError("delta must be an integer representing F_p.")
        self.counters.rectangle_update_calls += 1
        self.last_route = None
        p = self.p
        delta %= p
        if not rows or not columns or not delta:
            self.counters.no_op_updates += 1
            return version

        # E has changed row indices R and column indices C.  The panel is
        # (B^{-1})[C,R], in this order, not (B^{-1})[R,C].
        row_indices = tuple(i for i, _ in rows)
        col_indices = tuple(j for j, _ in columns)
        r = len(rows)
        c = len(columns)
        panel = tuple(
            tuple(self.backend.inverse_entry(version._root, j, i)
                  for i in row_indices)
            for j in col_indices
        )
        panel_reads = r * c
        self.counters.update_panel_reads += panel_reads
        local_changes = tuple((ri, cj, delta * rs * cs % p)
                              for ri, (_, rs) in enumerate(rows)
                              for cj, (_, cs) in enumerate(columns))
        changes = tuple((row_indices[ri], col_indices[cj], value)
                        for ri, cj, value in local_changes)
        determinant_tests = 0

        def determinant_ratio(e: list[list[int]]) -> int:
            nonlocal determinant_tests
            determinant_tests += 1
            self.counters.small_determinants_tested += 1
            # det(B+U E V^T)/det(B) = det(I_r+E*(B^{-1})[C,R]).
            small = [[(int(i == j)
                       + sum(e[i][a] * panel[a][j] for a in range(c))) % p
                      for j in range(r)] for i in range(r)]
            if r == 1:
                return small[0][0]
            return (small[0][0] * small[1][1]
                    - small[0][1] * small[1][0]) % p

        final_e = [[0] * c for _ in range(r)]
        for i, j, value in local_changes:
            final_e[i][j] = value
        if determinant_ratio(final_e) == 0:
            self.counters.singular_endpoint_rejections += 1
            raise SingularMatrixError("Rectangle addition has a singular endpoint.")

        chosen: int | None = None
        candidates_tested = 0
        for parameter in range(17):
            candidates_tested += 1
            self.counters.candidate_values_tested += 1
            e = [[0] * c for _ in range(r)]
            safe = True
            for scale in (parameter, 1 - parameter):
                for i, j, value in local_changes:
                    e[i][j] = (e[i][j] + scale * value) % p
                    if determinant_ratio(e) == 0:
                        safe = False
                        break
                if not safe:
                    break
            if safe:
                chosen = parameter
                break
        if chosen is None:
            # Each determinant has degree at most two because only two
            # rows change.  There are at most eight intermediate states,
            # so at most sixteen bad field values.  The root-count proof
            # excludes failure for prime p>=17 and
            # nonsingular endpoints; it indicates an implementation bug.
            raise AssertionError("No safe detour among 17 distinct field values.")

        root = version._root
        backend_updates = 0
        for scale in (chosen, 1 - chosen):
            for i, j, value in changes:
                addition = scale * value % p
                if addition:
                    root = self.backend.entry_update(root, i, j, addition)
                    backend_updates += 1
        self.counters.nontrivial_rectangle_updates += 1
        self.counters.safe_backend_updates += backend_updates
        self.last_route = RouteInfo(chosen, changes, candidates_tested,
                                   determinant_tests, panel_reads,
                                   backend_updates)
        return Version(root, self._owner)

    def what_if(self, version: Version,
                edits: Sequence[tuple[int, int, int, int, int]],
                response: tuple[int, int, int, int] | None = None
                ) -> WhatIfResult:
        """Evaluate simultaneous edits with zero backend entry updates.

        Each edit is (row_left,row_right,col_left,col_right,delta).
        If response is supplied, return the corresponding sum of the
        hypothetical inverse.  A singular endpoint has determinant zero
        and response=None.  Individual intermediate edits may be singular;
        only the simultaneous endpoint is evaluated.

        With s active rectangles, this uses O(s^2) current inverse-response
        queries and O(s^3) local field work.  This is a reference Woodbury
        implementation and does not use fast small-matrix multiplication.
        """
        self._check_version(version)
        if response is not None:
            if len(response) != 4:
                raise ValueError("Response bounds require four endpoints.")
            self._boundary(response[0], response[1])
            self._boundary(response[2], response[3])
        active = []
        for edit in edits:
            if len(edit) != 5:
                raise ValueError("An edit requires four endpoints and delta.")
            lo, hi, left, right, delta = edit
            rows = self._boundary(lo, hi)
            columns = self._boundary(left, right)
            if not isinstance(delta, int):
                raise TypeError("delta must be an integer representing F_p.")
            if rows and columns and delta % self.p:
                active.append((lo, hi, left, right, delta % self.p))
        self.counters.hypothetical_queries += 1
        s = len(active)
        determinant = self.backend.determinant(version._root)
        if not s:
            value = self.inverse_sum(version, *response) if response is not None else None
            return WhatIfResult(True, determinant, 1, value, 0)
        p = self.p
        # U_j = delta_j * 1_{row interval j}, V_j=1_{column interval j}.
        small = tuple(tuple(
            (int(i == j) + active[j][4]
             * self.inverse_sum(version, active[i][2], active[i][3],
                                active[j][0], active[j][1])) % p
            for j in range(s)) for i in range(s))
        try:
            small_inverse, ratio = _inverse_and_det(small, p)
        except SingularMatrixError:
            return WhatIfResult(False, 0, 0, None, s)
        value = None
        if response is not None:
            lo, hi, left, right = response
            current = self.inverse_sum(version, lo, hi, left, right)
            a = [edit[4] * self.inverse_sum(version, lo, hi, edit[0], edit[1]) % p
                 for edit in active]
            b = [self.inverse_sum(version, edit[2], edit[3], left, right)
                 for edit in active]
            correction = sum(a[i] * small_inverse[i][j] * b[j]
                             for i in range(s) for j in range(s)) % p
            value = (current - correction) % p
        return WhatIfResult(True, determinant * ratio % p, ratio, value, s)
