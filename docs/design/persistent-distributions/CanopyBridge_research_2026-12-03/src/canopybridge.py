"""CanopyBridge: persistent distributions and exact transport on a fixed tree.

The public entry point is ``CanopyBridge(TreeGeometry(parent, edge_length))``.
``build(weights)`` creates a ``Distribution``; its ``set_weight``,
``scale_subtree``, and ``scale_all`` methods return independent immutable versions.
``bridge.distance(a, b)`` returns the exact 1-Wasserstein distance between the
normalized versions. All numerical input is an ``int`` or ``fractions.Fraction``;
floating-point input is deliberately rejected by this exact reference.

Representation: heavy-first preorder makes every rooted subtree and every heavy
chain an interval. The primary tree stores subtree masses. A node handle is an
affine view of an immutable core. Full-cover actions change only the handle, so
independently transformed versions retain exact core identity. A second small
persistent segment tree stores local vertex weights for point assignment.

Arithmetic-operation bounds (exact-number bit costs are additional): construction
O(n), point assignment and subtree scaling O(log^2 n) time/new core nodes, and
global scaling O(1). A query visits a structural frontier and integrates an
affine residual over each common core. On one heavy chain, subtree masses are
nonincreasing, so an affine residual has at most one sign crossing. No hashing,
sampling, numerical tolerance, or mutating compression is used.

Only exact shared cores are certified equal. The implementation does not claim
that independently rebuilt equal arrays automatically have equal core identity.
Query handles are temporary views; queries allocate no persistent core nodes.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterator, Optional, Sequence, Union

Number = Union[int, Fraction]
Q = Fraction


def _rational(value: Number, name: str) -> Q:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{name} must be an int or Fraction")
    return Fraction(value)


def _nonnegative(value: Number, name: str) -> Q:
    result = _rational(value, name)
    if result < 0:
        raise ValueError(f"{name} must be nonnegative")
    return result


@dataclass(slots=True)
class UpdateStats:
    """Optional accumulating operation counters, excluding temporary handles.

    ``core_allocations`` counts primary subtree-mass cores;
    ``raw_allocations`` counts local-weight cores. ``range_add_calls`` and
    ``range_scale_calls`` count primary primitive interval updates, not their
    recursive segment-tree calls. A whole-version scale has no boundary work and
    is counted separately in ``global_scales``.
    """

    core_allocations: int = 0
    raw_allocations: int = 0
    range_add_calls: int = 0
    range_scale_calls: int = 0
    global_scales: int = 0
    primary_update_visits: int = 0
    raw_update_visits: int = 0

    @property
    def primitive_intervals(self) -> int:
        return self.range_add_calls + self.range_scale_calls

    @property
    def total_core_allocations(self) -> int:
        return self.core_allocations + self.raw_allocations


@dataclass(slots=True)
class QueryStats:
    """Optional accumulating query counters.

    ``visits`` counts paired-core comparison calls. ``crossing_visits`` counts
    visits inside a one-core affine absolute-value integral. Their sum is a
    reproducible structural-work counter, not a wall-clock prediction.
    """

    visits: int = 0
    shared_core_calls: int = 0
    crossing_visits: int = 0
    sign_prunes: int = 0
    zero_shortcuts: int = 0
    leaf_comparisons: int = 0

    @property
    def total_visits(self) -> int:
        return self.visits + self.crossing_visits


@dataclass(frozen=True, slots=True, eq=False, init=False)
class TreeGeometry:
    """A validated fixed weighted rooted tree and its heavy-light indexing.

    ``parent[v]`` is the parent vertex, with ``parent[root] == -1``.
    ``edge_length[v]`` is the length of the parent edge; its root entry must be
    zero. Other edge lengths may be zero. Vertex names are the integers 0..n-1.
    All arrays exposed by this object are immutable tuples. Construction is
    iterative and works on very deep input trees without Python recursion.
    """

    parent: tuple[int, ...]
    edge_length: tuple[Q, ...]
    root: int
    n: int
    children: tuple[tuple[int, ...], ...]
    preorder: tuple[int, ...]
    position: tuple[int, ...]
    subtree_size: tuple[int, ...]
    heavy_child: tuple[int, ...]
    chain_head: tuple[int, ...]
    chain_at: tuple[int, ...]

    def __init__(
        self,
        parent: Sequence[int],
        edge_length: Sequence[Number],
        root: int = 0,
    ) -> None:
        n = len(parent)
        if n == 0:
            raise ValueError("a tree must have at least one vertex")
        if isinstance(root, bool) or not isinstance(root, int) or not 0 <= root < n:
            raise ValueError("root must identify a vertex")
        if len(edge_length) != n:
            raise ValueError("parent and edge_length must have equal lengths")
        p = tuple(parent)
        if any(isinstance(x, bool) or not isinstance(x, int) for x in p):
            raise TypeError("parent entries must be integers")
        if p[root] != -1:
            raise ValueError("parent[root] must be -1")
        children: list[list[int]] = [[] for _ in range(n)]
        for v in range(n):
            if v == root:
                continue
            if not 0 <= p[v] < n or p[v] == v:
                raise ValueError("each nonroot vertex needs a distinct valid parent")
            children[p[v]].append(v)
        edge = tuple(_nonnegative(x, "edge length") for x in edge_length)
        if edge[root] != 0:
            raise ValueError("the root edge length must be zero")

        order: list[int] = []
        stack = [root]
        while stack:
            v = stack.pop()
            order.append(v)
            stack.extend(reversed(children[v]))
        # With one parent per nonroot vertex, a reachable component cannot have
        # a cycle; disconnected cycles are detected by this cardinality check.
        if len(order) != n:
            raise ValueError("parent must describe one connected rooted tree")

        size = [1] * n
        heavy = [-1] * n
        for v in reversed(order):
            largest = 0
            for child in children[v]:
                size[v] += size[child]
                if size[child] > largest:
                    largest = size[child]
                    heavy[v] = child

        pre: list[int] = []
        position = [0] * n
        heads = [0] * n
        work = [(root, root)]
        while work:
            v, head = work.pop()
            position[v] = len(pre)
            pre.append(v)
            heads[v] = head
            for child in reversed(children[v]):
                if child != heavy[v]:
                    work.append((child, child))
            if heavy[v] != -1:
                work.append((heavy[v], head))

        values = {
            "parent": p,
            "edge_length": edge,
            "root": root,
            "n": n,
            "children": tuple(tuple(row) for row in children),
            "preorder": tuple(pre),
            "position": tuple(position),
            "subtree_size": tuple(size),
            "heavy_child": tuple(heavy),
            "chain_head": tuple(heads),
            "chain_at": tuple(heads[v] for v in pre),
        }
        for name, value in values.items():
            object.__setattr__(self, name, value)

    def check_vertex(self, vertex: int) -> None:
        if (
            isinstance(vertex, bool)
            or not isinstance(vertex, int)
            or not 0 <= vertex < self.n
        ):
            raise IndexError("vertex is outside the tree")

    def subtree_interval(self, vertex: int) -> tuple[int, int]:
        """Return the half-open heavy-first interval of a rooted subtree."""
        self.check_vertex(vertex)
        lo = self.position[vertex]
        return lo, lo + self.subtree_size[vertex]

    def ancestor_intervals(self, vertex: int) -> Iterator[tuple[int, int]]:
        """Yield disjoint chain-pure intervals from vertex through the root.

        The vertex and root are included. Intervals are returned from the lower
        chains upward, and there are O(log n) of them.
        """
        self.check_vertex(vertex)
        v = vertex
        while self.chain_head[v] != self.root:
            head = self.chain_head[v]
            yield self.position[head], self.position[v] + 1
            v = self.parent[head]
        yield self.position[self.root], self.position[v] + 1


@dataclass(frozen=True, slots=True, eq=False)
class _Core:
    lo: int
    hi: int
    left: Optional[_Handle]
    right: Optional[_Handle]
    weighted_sum: Q
    edge_sum: Q
    first: Q
    last: Q
    chain_pure: bool


@dataclass(frozen=True, slots=True)
class _Handle:
    core: _Core
    a: Q = Q(1)
    b: Q = Q(0)


def _weighted(handle: _Handle) -> Q:
    return handle.a * handle.core.weighted_sum + handle.b * handle.core.edge_sum


def _first(handle: _Handle) -> Q:
    return handle.a * handle.core.first + handle.b


def _last(handle: _Handle) -> Q:
    return handle.a * handle.core.last + handle.b


def _affine(handle: _Handle, a: Q, b: Q) -> _Handle:
    if a == 1 and b == 0:
        return handle
    if b != 0 and not handle.core.chain_pure:
        raise AssertionError("additive actions must stay within one heavy chain")
    return _Handle(handle.core, a * handle.a, a * handle.b + b)


def _children(handle: _Handle) -> tuple[_Handle, _Handle]:
    core = handle.core
    if core.left is None or core.right is None:
        raise AssertionError("a leaf has no children")
    return (
        _affine(core.left, handle.a, handle.b),
        _affine(core.right, handle.a, handle.b),
    )


def _join(
    left: _Handle,
    right: _Handle,
    geometry: TreeGeometry,
    stats: Optional[UpdateStats],
) -> _Handle:
    lo, hi = left.core.lo, right.core.hi
    if stats is not None:
        stats.core_allocations += 1
    return _Handle(
        _Core(
            lo,
            hi,
            left,
            right,
            _weighted(left) + _weighted(right),
            left.core.edge_sum + right.core.edge_sum,
            _first(left),
            _last(right),
            geometry.chain_at[lo] == geometry.chain_at[hi - 1],
        )
    )


def _build_primary(
    geometry: TreeGeometry, masses: Sequence[Q], lo: int, hi: int
) -> _Handle:
    if hi - lo == 1:
        v = geometry.preorder[lo]
        mass, length = masses[v], geometry.edge_length[v]
        return _Handle(_Core(lo, hi, None, None, length * mass, length, mass, mass, True))
    mid = (lo + hi) // 2
    return _join(
        _build_primary(geometry, masses, lo, mid),
        _build_primary(geometry, masses, mid, hi),
        geometry,
        None,
    )


def _update_primary(
    handle: _Handle,
    lo: int,
    hi: int,
    a: Q,
    b: Q,
    geometry: TreeGeometry,
    stats: Optional[UpdateStats],
) -> _Handle:
    if stats is not None:
        stats.primary_update_visits += 1
    core = handle.core
    if hi <= core.lo or core.hi <= lo:
        return handle
    if lo <= core.lo and core.hi <= hi:
        return _affine(handle, a, b)
    left, right = _children(handle)
    left = _update_primary(left, lo, hi, a, b, geometry, stats)
    right = _update_primary(right, lo, hi, a, b, geometry, stats)
    return _join(left, right, geometry, stats)


def _point_primary(handle: _Handle, position: int) -> Q:
    while handle.core.hi - handle.core.lo > 1:
        left, right = _children(handle)
        handle = left if position < left.core.hi else right
    return _first(handle)


@dataclass(frozen=True, slots=True, eq=False)
class _RawCore:
    lo: int
    hi: int
    total: Q
    left: Optional[_RawHandle]
    right: Optional[_RawHandle]


@dataclass(frozen=True, slots=True)
class _RawHandle:
    core: _RawCore
    factor: Q = Q(1)


def _raw_total(handle: _RawHandle) -> Q:
    return handle.factor * handle.core.total


def _raw_scale(handle: _RawHandle, factor: Q) -> _RawHandle:
    return handle if factor == 1 else _RawHandle(handle.core, factor * handle.factor)


def _raw_children(handle: _RawHandle) -> tuple[_RawHandle, _RawHandle]:
    if handle.core.left is None or handle.core.right is None:
        raise AssertionError("a raw leaf has no children")
    return (
        _raw_scale(handle.core.left, handle.factor),
        _raw_scale(handle.core.right, handle.factor),
    )


def _raw_join(
    left: _RawHandle, right: _RawHandle, stats: Optional[UpdateStats]
) -> _RawHandle:
    if stats is not None:
        stats.raw_allocations += 1
    return _RawHandle(
        _RawCore(left.core.lo, right.core.hi, _raw_total(left) + _raw_total(right), left, right)
    )


def _build_raw(weights: Sequence[Q], lo: int, hi: int) -> _RawHandle:
    if hi - lo == 1:
        return _RawHandle(_RawCore(lo, hi, weights[lo], None, None))
    mid = (lo + hi) // 2
    return _raw_join(_build_raw(weights, lo, mid), _build_raw(weights, mid, hi), None)


def _raw_range_scale(
    handle: _RawHandle, lo: int, hi: int, factor: Q, stats: Optional[UpdateStats]
) -> _RawHandle:
    if stats is not None:
        stats.raw_update_visits += 1
    core = handle.core
    if hi <= core.lo or core.hi <= lo:
        return handle
    if lo <= core.lo and core.hi <= hi:
        return _raw_scale(handle, factor)
    left, right = _raw_children(handle)
    return _raw_join(
        _raw_range_scale(left, lo, hi, factor, stats),
        _raw_range_scale(right, lo, hi, factor, stats),
        stats,
    )


def _raw_point_set(
    handle: _RawHandle, position: int, value: Q, stats: Optional[UpdateStats]
) -> _RawHandle:
    if stats is not None:
        stats.raw_update_visits += 1
    core = handle.core
    if core.hi - core.lo == 1:
        if stats is not None:
            stats.raw_allocations += 1
        return _RawHandle(_RawCore(core.lo, core.hi, value, None, None))
    left, right = _raw_children(handle)
    if position < left.core.hi:
        left = _raw_point_set(left, position, value, stats)
    else:
        right = _raw_point_set(right, position, value, stats)
    return _raw_join(left, right, stats)


def _raw_point(handle: _RawHandle, position: int) -> Q:
    while handle.core.hi - handle.core.lo > 1:
        left, right = _raw_children(handle)
        handle = left if position < left.core.hi else right
    return _raw_total(handle)


def _raw_values(handle: _RawHandle) -> Iterator[Q]:
    stack = [handle]
    while stack:
        item = stack.pop()
        if item.core.hi - item.core.lo == 1:
            yield _raw_total(item)
        else:
            left, right = _raw_children(item)
            stack.append(right)
            stack.append(left)


@dataclass(frozen=True, slots=True, eq=False)
class Distribution:
    """An immutable nonnegative measure on the fixed tree vertices.

    Methods return a new version and retain all old versions. Zero-total measures
    are valid storage objects but cannot be normalized for probability transport.
    Use ``bridge.build`` rather than invoking this low-level constructor.
    """

    geometry: TreeGeometry
    _mass_root: _Handle
    _raw_root: _RawHandle

    @property
    def total(self) -> Q:
        """Total unnormalized vertex mass, in O(1)."""
        return _raw_total(self._raw_root)

    @property
    def weighted_depth_sum(self) -> Q:
        """Return sum_v weight(v) * distance(root, v), in O(1).

        Equivalently, this is sum_e length(e) * subtree_mass(e).
        """
        return _weighted(self._mass_root)

    def weight(self, vertex: int) -> Q:
        """Read one vertex's local weight in O(log n)."""
        self.geometry.check_vertex(vertex)
        return _raw_point(self._raw_root, self.geometry.position[vertex])

    def subtree_mass(self, vertex: int) -> Q:
        """Read the total weight in a rooted subtree in O(log n)."""
        self.geometry.check_vertex(vertex)
        return _point_primary(self._mass_root, self.geometry.position[vertex])

    def weights(self) -> tuple[Q, ...]:
        """Materialize local weights in vertex-number order in O(n)."""
        result = [Q(0)] * self.geometry.n
        for vertex, value in zip(self.geometry.preorder, _raw_values(self._raw_root)):
            result[vertex] = value
        return tuple(result)

    def set_weight(
        self, vertex: int, value: Number, stats: Optional[UpdateStats] = None
    ) -> Distribution:
        """Assign one nonnegative local weight; O(log^2 n) time/new core nodes."""
        self.geometry.check_vertex(vertex)
        new_value = _nonnegative(value, "weight")
        old_value = self.weight(vertex)
        if new_value == old_value:
            return self
        delta = new_value - old_value
        primary = self._mass_root
        for lo, hi in self.geometry.ancestor_intervals(vertex):
            if stats is not None:
                stats.range_add_calls += 1
            primary = _update_primary(primary, lo, hi, Q(1), delta, self.geometry, stats)
        raw = _raw_point_set(self._raw_root, self.geometry.position[vertex], new_value, stats)
        return Distribution(self.geometry, primary, raw)

    def scale_subtree(
        self, vertex: int, factor: Number, stats: Optional[UpdateStats] = None
    ) -> Distribution:
        """Scale local weights in a rooted subtree, including its root.

        The factor can be zero. The subtree-mass interval is scaled, and all
        proper ancestors receive the corresponding additive change. No division
        by a previous tag occurs, so zero scale followed by edits is supported.
        Worst-case time and new-core space are O(log^2 n).
        """
        self.geometry.check_vertex(vertex)
        c = _nonnegative(factor, "scale factor")
        if c == 1:
            return self
        if vertex == self.geometry.root:
            return self.scale_all(c, stats=stats)
        old_mass = self.subtree_mass(vertex)
        if old_mass == 0:
            return self
        lo, hi = self.geometry.subtree_interval(vertex)
        if stats is not None:
            stats.range_scale_calls += 1
        primary = _update_primary(self._mass_root, lo, hi, c, Q(0), self.geometry, stats)
        delta = (c - 1) * old_mass
        for a, b in self.geometry.ancestor_intervals(self.geometry.parent[vertex]):
            if stats is not None:
                stats.range_add_calls += 1
            primary = _update_primary(primary, a, b, Q(1), delta, self.geometry, stats)
        raw = _raw_range_scale(self._raw_root, lo, hi, c, stats)
        return Distribution(self.geometry, primary, raw)

    def scale_all(
        self, factor: Number, stats: Optional[UpdateStats] = None
    ) -> Distribution:
        """Scale the entire measure in O(1), allocating no core nodes."""
        c = _nonnegative(factor, "scale factor")
        if c == 1 or self.total == 0:
            return self
        if stats is not None:
            stats.global_scales += 1
        return Distribution(
            self.geometry,
            _affine(self._mass_root, c, Q(0)),
            _raw_scale(self._raw_root, c),
        )


def _integrate_affine(core: _Core, alpha: Q, beta: Q, stats: QueryStats) -> Q:
    """Integrate |alpha * core_value + beta| on one heavy-chain segment.

    Intrinsic cores created during an update need not themselves be monotone.
    Here, if alpha is nonzero, a valid published input view has positive slope
    over this core, which certifies intrinsic monotonicity. If alpha is zero the
    core is never inspected for monotonicity. This distinction matters after
    zero scalings and during temporary subtree/ancestor repairs.
    """
    stats.crossing_visits += 1
    if alpha == 0:
        stats.sign_prunes += 1
        return abs(beta) * core.edge_sum
    first = alpha * core.first + beta
    last = alpha * core.last + beta
    signed = alpha * core.weighted_sum + beta * core.edge_sum
    if first >= 0 and last >= 0:
        stats.sign_prunes += 1
        return signed
    if first <= 0 and last <= 0:
        stats.sign_prunes += 1
        return -signed
    if core.left is None or core.right is None:
        raise AssertionError("a singleton cannot have a strict sign crossing")
    left, right = core.left, core.right
    return _integrate_affine(
        left.core, alpha * left.a, alpha * left.b + beta, stats
    ) + _integrate_affine(right.core, alpha * right.a, alpha * right.b + beta, stats)


def _compare(left: _Handle, right: _Handle, stats: QueryStats) -> Q:
    stats.visits += 1
    lc, rc = left.core, right.core
    if left.a == 0 and left.b == 0:
        stats.zero_shortcuts += 1
        return _weighted(right)
    if right.a == 0 and right.b == 0:
        stats.zero_shortcuts += 1
        return _weighted(left)
    if lc is rc:
        stats.shared_core_calls += 1
        alpha, beta = left.a - right.a, left.b - right.b
        if alpha == 0:
            stats.sign_prunes += 1
            return abs(beta) * lc.edge_sum
        if lc.chain_pure:
            return _integrate_affine(lc, alpha, beta, stats)
        if beta != 0:
            raise AssertionError("mixed-chain shared cores cannot carry offsets")
        stats.sign_prunes += 1
        return abs(alpha) * lc.weighted_sum
    if lc.hi - lc.lo == 1:
        stats.leaf_comparisons += 1
        return abs(_first(left) - _first(right)) * lc.edge_sum
    if lc.chain_pure:
        # Each complete published view is nonincreasing on a heavy chain.
        # Disjoint value ranges certify the sign even for different cores.
        if _last(left) >= _first(right):
            stats.sign_prunes += 1
            return _weighted(left) - _weighted(right)
        if _last(right) >= _first(left):
            stats.sign_prunes += 1
            return _weighted(right) - _weighted(left)
    ll, lr = _children(left)
    rl, rr = _children(right)
    return _compare(ll, rl, stats) + _compare(lr, rr, stats)


class CanopyBridge:
    """Factory and exact tree-transport queries for one ``TreeGeometry``.

    Example::

        g = TreeGeometry([-1, 0, 0, 1], [0, 2, 3, 1])
        bridge = CanopyBridge(g)
        a = bridge.build([1, 2, 3, 4])
        b = a.scale_subtree(1, Fraction(1, 2)).set_weight(2, 5)
        cost = bridge.distance(a, b)  # exact Fraction, normalized by default

    Different bridges can share a geometry object. Queries require geometry
    identity so that exact core comparisons and index alignment are meaningful.
    """

    __slots__ = ("geometry",)

    def __init__(self, geometry: TreeGeometry) -> None:
        if not isinstance(geometry, TreeGeometry):
            raise TypeError("geometry must be a TreeGeometry")
        self.geometry = geometry

    def build(self, weights: Sequence[Number]) -> Distribution:
        """Construct a measure from local vertex weights in O(n)."""
        g = self.geometry
        if len(weights) != g.n:
            raise ValueError("weights must have one entry per vertex")
        local = tuple(_nonnegative(x, "weight") for x in weights)
        masses = list(local)
        for vertex in reversed(g.preorder):
            if vertex != g.root:
                masses[g.parent[vertex]] += masses[vertex]
        primary = _build_primary(g, masses, 0, g.n)
        raw = _build_raw(tuple(local[v] for v in g.preorder), 0, g.n)
        return Distribution(g, primary, raw)

    def _check(self, left: Distribution, right: Distribution) -> None:
        if not isinstance(left, Distribution) or not isinstance(right, Distribution):
            raise TypeError("both inputs must be Distribution objects")
        if left.geometry is not self.geometry or right.geometry is not self.geometry:
            raise ValueError("both inputs must use this exact TreeGeometry object")

    def _normalizers(
        self, left: Distribution, right: Distribution, normalize: bool
    ) -> tuple[Q, Q]:
        self._check(left, right)
        a, b = left.total, right.total
        if normalize:
            if a <= 0 or b <= 0:
                raise ValueError("normalization requires two positive total masses")
            return Q(1) / a, Q(1) / b
        if a != b:
            raise ValueError("unnormalized transport requires equal total masses")
        return Q(1), Q(1)

    def distance(
        self,
        left: Distribution,
        right: Distribution,
        normalize: bool = True,
        stats: Optional[QueryStats] = None,
    ) -> Q:
        """Return exact tree 1-Wasserstein transport cost.

        By default the input measures are normalized independently. With
        ``normalize=False``, their total masses must be equal; two zero measures
        are then allowed. The cost is sum_e length(e) * |subtree mass difference|.
        A query changes no stored core or version. ``QueryStats`` is optional
        mutable diagnostic output, never part of the persistent structure.
        """
        a, b = self._normalizers(left, right, normalize)
        counters = stats if stats is not None else QueryStats()
        return _compare(_affine(left._mass_root, a, Q(0)), _affine(right._mass_root, b, Q(0)), counters)

    def flow_discrepancy(
        self,
        left: Distribution,
        right: Distribution,
        stats: Optional[QueryStats] = None,
    ) -> Q:
        """Return the unnormalized cut-flow seminorm for arbitrary totals.

        Unequal-total inputs are permitted here. This is a discrepancy with the
        root absorbing excess mass, not balanced Wasserstein transport.
        """
        self._check(left, right)
        counters = stats if stats is not None else QueryStats()
        return _compare(left._mass_root, right._mass_root, counters)

    def weighted_unifrac(
        self,
        left: Distribution,
        right: Distribution,
        stats: Optional[QueryStats] = None,
    ) -> Q:
        """Return normalized weighted UniFrac, with exact rational arithmetic.

        For p_e and q_e the independently normalized subtree masses, the result
        is sum_e length(e)|p_e-q_e| / sum_e length(e)(p_e+q_e).
        Positive input totals are required. If the denominator is zero, both
        laws live in the root's zero-distance component and the result is zero.
        This ratio is a separate dissimilarity, not a claim of metricity.
        """
        a, b = self._normalizers(left, right, True)
        denominator = a * left.weighted_depth_sum + b * right.weighted_depth_sum
        if denominator == 0:
            return Q(0)
        counters = stats if stats is not None else QueryStats()
        numerator = _compare(
            _affine(left._mass_root, a, Q(0)),
            _affine(right._mass_root, b, Q(0)),
            counters,
        )
        return numerator / denominator

    def edge_flow(
        self,
        left: Distribution,
        right: Distribution,
        vertex: int,
        normalize: bool = True,
    ) -> Q:
        """Read signed optimal net flow toward a parent in O(log n).

        Positive means excess source mass in this subtree travels toward its
        parent. The root has no parent edge and returns zero. This returns net
        edge flow, not a fully materialized source-to-target coupling.
        """
        self.geometry.check_vertex(vertex)
        a, b = self._normalizers(left, right, normalize)
        if vertex == self.geometry.root:
            return Q(0)
        return a * left.subtree_mass(vertex) - b * right.subtree_mass(vertex)


__all__ = ["CanopyBridge", "Distribution", "TreeGeometry", "QueryStats", "UpdateStats"]
