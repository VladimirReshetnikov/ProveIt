"""CDFMerge: exact persistent aggregation of cumulative distributions.

The implementation uses Fraction throughout. Complexity counters measure tree
work, not bit complexity. No merge-history expression is retained in an output.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Sequence

Q = Fraction


def rational(value: int | Fraction) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("Use integers or Fraction objects, not floats.")
    return Q(value)


@dataclass
class Stats:
    allocated_cores: int = 0
    update_visits: int = 0
    query_visits: int = 0
    merge_visits: int = 0
    shared_stops: int = 0
    order_splits: int = 0
    structure_splits: int = 0
    leaf_repairs: int = 0
    reused_input_blocks: int = 0
    synthesized_blocks: int = 0
    sorted_orders: int = 0


@dataclass(frozen=True, slots=True, eq=False)
class Core:
    lo: int
    hi: int
    left: Handle | None
    right: Handle | None
    mass: Fraction
    first_moment: Fraction


@dataclass(frozen=True, slots=True, eq=False)
class Handle:
    scale: Fraction
    core: Core

    @property
    def mass(self) -> Fraction:
        return self.scale * self.core.mass


def _scaled(handle: Handle, factor: Fraction) -> Handle:
    if factor == 1:
        return handle
    return Handle(factor * handle.scale, handle.core)


def _children(handle: Handle) -> tuple[Handle, Handle]:
    core = handle.core
    assert core.left is not None and core.right is not None
    return _scaled(core.left, handle.scale), _scaled(core.right, handle.scale)


def _join(left: Handle, right: Handle, stats: Stats | None) -> Handle:
    assert left.core.hi == right.core.lo
    if stats is not None:
        stats.allocated_cores += 1
    return Handle(Q(1), Core(
        left.core.lo, right.core.hi, left, right,
        left.mass + right.mass,
        left.scale * left.core.first_moment +
        right.scale * right.core.first_moment,
    ))


class Arena:
    """One immutable, ordered coordinate universe shared by all its versions."""

    def __init__(self, coordinates: Iterable[int | Fraction]):
        self.coordinates = tuple(rational(x) for x in coordinates)
        self.n = len(self.coordinates)
        if not self.n:
            raise ValueError("At least one coordinate is required.")
        if any(a >= b for a, b in zip(self.coordinates, self.coordinates[1:])):
            raise ValueError("Coordinates must be strictly increasing.")
        self.size = 1 << (self.n - 1).bit_length()
        # Position-specific unit leaves are shared by every build/assignment.
        self._leaves = tuple(
            Core(i, i + 1, None, None, Q(1),
                 self.coordinates[i] if i < self.n else self.coordinates[-1])
            for i in range(self.size)
        )

    def build(self, weights: Iterable[int | Fraction], *,
              stats: Stats | None = None) -> Version:
        values = tuple(rational(x) for x in weights)
        if len(values) != self.n or any(x < 0 for x in values):
            raise ValueError("Expected n nonnegative weights.")
        padded = values + (Q(0),) * (self.size - self.n)

        def rec(lo: int, hi: int) -> Handle:
            if hi - lo == 1:
                return Handle(padded[lo], self._leaves[lo])
            mid = (lo + hi) // 2
            return _join(rec(lo, mid), rec(mid, hi), stats)

        return Version(self, rec(0, self.size))


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    arena: Arena
    root: Handle

    @property
    def total(self) -> Fraction:
        return self.root.mass

    def normalized(self) -> Version:
        if self.total <= 0:
            raise ValueError("A probability distribution needs positive total mass.")
        return Version(self.arena, _scaled(self.root, 1 / self.total))

    def fork(self) -> Version:
        return self

    def scale(self, lo: int, hi: int, factor: int | Fraction, *,
              stats: Stats | None = None) -> Version:
        """Multiply raw weights on [lo,hi); normalization is implicit at merge."""
        self._bounds(lo, hi)
        factor = rational(factor)
        if factor < 0:
            raise ValueError("A multiplier cannot be negative.")
        if lo == hi or factor == 1:
            return self
        if lo == 0 and hi == self.arena.n:
            return Version(self.arena, _scaled(self.root, factor))

        def rec(handle: Handle) -> Handle:
            if stats is not None:
                stats.update_visits += 1
            node = handle.core
            if hi <= node.lo or node.hi <= lo:
                return handle
            if lo <= node.lo and node.hi <= hi:
                return _scaled(handle, factor)
            left, right = _children(handle)
            return _join(rec(left), rec(right), stats)

        return Version(self.arena, rec(self.root))

    def set(self, index: int, value: int | Fraction, *,
            stats: Stats | None = None) -> Version:
        if not 0 <= index < self.arena.n:
            raise IndexError(index)
        value = rational(value)
        if value < 0:
            raise ValueError("A weight cannot be negative.")

        def rec(handle: Handle) -> Handle:
            if stats is not None:
                stats.update_visits += 1
            node = handle.core
            if node.hi - node.lo == 1:
                return Handle(value, self.arena._leaves[index])
            left, right = _children(handle)
            if index < left.core.hi:
                left = rec(left)
            else:
                right = rec(right)
            return _join(left, right, stats)

        return Version(self.arena, rec(self.root))

    def get(self, index: int, *, stats: Stats | None = None) -> Fraction:
        if not 0 <= index < self.arena.n:
            raise IndexError(index)
        handle = self.root
        while True:
            if stats is not None:
                stats.query_visits += 1
            node = handle.core
            if node.hi - node.lo == 1:
                return handle.mass
            left, right = _children(handle)
            handle = left if index < left.core.hi else right

    def _bounds(self, lo: int, hi: int) -> None:
        if not (isinstance(lo, int) and isinstance(hi, int) and
                0 <= lo <= hi <= self.arena.n):
            raise IndexError((lo, hi))

    def range_mass(self, lo: int, hi: int, *,
                   stats: Stats | None = None) -> Fraction:
        self._bounds(lo, hi)

        def rec(handle: Handle) -> Fraction:
            if stats is not None:
                stats.query_visits += 1
            node = handle.core
            if hi <= node.lo or node.hi <= lo:
                return Q(0)
            if lo <= node.lo and node.hi <= hi:
                return handle.mass
            left, right = _children(handle)
            return rec(left) + rec(right)

        return rec(self.root)

    def cdf(self, index: int, *, stats: Stats | None = None) -> Fraction:
        if not -1 <= index < self.arena.n:
            raise IndexError(index)
        if self.total <= 0:
            raise ValueError("Zero-total version has no normalized CDF.")
        return self.range_mass(0, index + 1, stats=stats) / self.total

    def select_mass(self, target: int | Fraction, *,
                    stats: Stats | None = None) -> int:
        """First i with raw prefix mass strictly greater than target."""
        target = rational(target)
        if not 0 <= target < self.total:
            raise ValueError("Selection target must lie in [0,total).")
        handle = self.root
        while True:
            if stats is not None:
                stats.query_visits += 1
            node = handle.core
            if node.hi - node.lo == 1:
                assert node.lo < self.arena.n
                return node.lo
            left, right = _children(handle)
            if target < left.mass:
                handle = left
            else:
                target -= left.mass
                handle = right

    def mean(self) -> Fraction:
        if self.total <= 0:
            raise ValueError("Zero-total version has no normalized mean.")
        return self.root.scale * self.root.core.first_moment / self.total

    def materialize(self, *, normalize: bool = False) -> list[Fraction]:
        if normalize and self.total <= 0:
            raise ValueError("Cannot normalize zero mass.")
        result: list[Fraction] = []

        def rec(handle: Handle) -> None:
            node = handle.core
            if node.lo >= self.arena.n:
                return
            if node.hi - node.lo == 1:
                result.append(handle.mass)
                return
            left, right = _children(handle)
            rec(left)
            rec(right)

        rec(self.root)
        if normalize:
            total = self.total
            return [x / total for x in result]
        return result


class Aggregator:
    """A weighted CDF quantile or an ordered weighted CDF mean."""

    def __init__(self, m: int, *,
                 input_weights: Sequence[int | Fraction] | None = None,
                 rank_weights: Sequence[int | Fraction] | None = None,
                 quantile: int | Fraction = Q(1, 2)):
        if m < 1:
            raise ValueError("At least one distribution is required.")
        self.m = m
        self.quantile = rational(quantile)
        if not 0 <= self.quantile <= 1:
            raise ValueError("Quantile must lie in [0,1].")
        if input_weights is not None and rank_weights is not None:
            raise ValueError("Input weights and rank weights are distinct modes.")
        chosen = rank_weights if rank_weights is not None else input_weights
        weights = tuple(Q(1) for _ in range(m)) if chosen is None else tuple(
            rational(x) for x in chosen)
        if len(weights) != m or any(x < 0 for x in weights) or sum(weights) <= 0:
            raise ValueError("Expected m nonnegative aggregation weights, some positive.")
        total = sum(weights, Q(0))
        self.weights = tuple(x / total for x in weights)
        self.is_owa = rank_weights is not None

    def order(self, values: Sequence[Fraction],
              stats: Stats | None = None) -> tuple[int, ...]:
        if stats is not None:
            stats.sorted_orders += 1
        return tuple(sorted(range(self.m), key=lambda j: (values[j], j)))

    def coefficients(self, order: Sequence[int]) -> tuple[Fraction, ...]:
        if self.is_owa:
            coefficients = [Q(0)] * self.m
            for rank, j in enumerate(order):
                coefficients[j] = self.weights[rank]
            return tuple(coefficients)
        cumulative = Q(0)
        for j in order:
            if self.weights[j] == 0:
                continue
            cumulative += self.weights[j]
            if self.quantile == 0 or cumulative >= self.quantile:
                return tuple(Q(i == j) for i in range(self.m))
        raise AssertionError("Positive aggregation mass was lost.")

    def evaluate(self, values: Sequence[Fraction], *,
                 order: Sequence[int] | None = None,
                 stats: Stats | None = None) -> Fraction:
        if order is None:
            order = self.order(values, stats)
        coefficients = self.coefficients(order)
        return sum((a * b for a, b in zip(coefficients, values)), Q(0))


def _merge_impl(versions: Sequence[Version], *,
              input_weights: Sequence[int | Fraction] | None = None,
              rank_weights: Sequence[int | Fraction] | None = None,
              quantile: int | Fraction = Q(1, 2),
              stats: Stats | None = None,
              compute_objective: bool = False) -> tuple[Version, Fraction]:
    """Return an ordinary normalized persistent version of the CDF aggregate.

    Default: the lower, equally weighted CDF median. It minimizes the sum of
    W1 distances. No dense CDF array, ancestor log, or symbolic merge node is
    created. Inputs may themselves be earlier merge results.
    """
    versions = tuple(versions)
    if not versions:
        raise ValueError("At least one distribution is required.")
    arena = versions[0].arena
    if any(v.arena is not arena for v in versions):
        raise ValueError("Inputs must use the same coordinate arena.")
    if any(v.total <= 0 for v in versions):
        raise ValueError("All input distributions must have positive mass.")
    aggregate = Aggregator(len(versions), input_weights=input_weights,
                           rank_weights=rank_weights, quantile=quantile)
    if compute_objective and aggregate.is_owa:
        raise ValueError("The optional objective is for weighted quantiles, not OWA.")
    roots = tuple(_scaled(v.root, 1 / v.total) for v in versions)
    objective = Q(0)

    def gap_span(node: Core) -> Fraction:
        x = arena.coordinates
        return x[min(node.hi, arena.n - 1)] - x[min(node.lo, arena.n - 1)]

    def pinball(delta: Fraction) -> Fraction:
        return (aggregate.quantile * delta if delta >= 0 else
                -(1 - aggregate.quantile) * delta)

    def rec(handles: tuple[Handle, ...], before: tuple[Fraction, ...]
            ) -> tuple[Handle, tuple[Fraction, ...]]:
        nonlocal objective
        if stats is not None:
            stats.merge_visits += 1
        node = handles[0].core
        masses = tuple(h.mass for h in handles)
        after = tuple(c + mass for c, mass in zip(before, masses))
        positive = [j for j, mass in enumerate(masses) if mass > 0]
        source = handles[positive[0]].core if positive else node
        shared = all(handles[j].core is source for j in positive)

        # At an atom the selected CDF can change across its jump. Always take
        # the aggregate CDF difference, never just its newly selected mass.
        if node.hi - node.lo == 1:
            order_before = aggregate.order(before, stats)
            order_after = aggregate.order(after, stats)
            value_after = aggregate.evaluate(after, order=order_after)
            jump = value_after - aggregate.evaluate(before, order=order_before)
            assert jump >= 0
            if compute_objective:
                objective += gap_span(node) * sum((
                    w * pinball(c - value_after)
                    for w, c in zip(aggregate.weights, after)), Q(0))
            if stats is not None:
                stats.leaf_repairs += 1
            return Handle(jump, arena._leaves[node.lo]), after

        if shared:
            order_before = aggregate.order(before, stats)
            order_after = aggregate.order(after, stats)
            if order_before == order_after:
                coefficients = aggregate.coefficients(order_before)
                scales = tuple(handles[j].scale if masses[j] > 0 else Q(0)
                               for j in range(len(handles)))
                scale = sum((c * a for c, a in zip(coefficients, scales)), Q(0))
                if compute_objective:
                    selected = coefficients.index(Q(1))
                    position = {j: rank for rank, j in enumerate(order_before)}
                    constant = slope = Q(0)
                    for j, weight in enumerate(aggregate.weights):
                        factor = (aggregate.quantile if position[j] >= position[selected]
                                  else -(1 - aggregate.quantile))
                        constant += weight * factor * (before[j] - before[selected])
                        slope += weight * factor * (scales[j] - scale)
                    right_x = arena.coordinates[min(node.hi, arena.n - 1)]
                    prefix_first_moment = right_x * source.mass - source.first_moment
                    objective += constant * gap_span(node) + slope * prefix_first_moment
                if stats is not None:
                    stats.shared_stops += 1
                    if any(scale == handles[j].scale and
                           source is handles[j].core for j in positive):
                        stats.reused_input_blocks += 1
                    else:
                        stats.synthesized_blocks += 1
                return Handle(scale, source), after
            if stats is not None:
                stats.order_splits += 1
        elif stats is not None:
            stats.structure_splits += 1

        children = tuple(_children(h) for h in handles)
        left_handles = tuple(pair[0] for pair in children)
        right_handles = tuple(pair[1] for pair in children)
        left, middle = rec(left_handles, before)
        right, outgoing = rec(right_handles, middle)
        assert outgoing == after
        return _join(left, right, stats), outgoing

    result, outgoing = rec(roots, (Q(0),) * len(roots))
    assert all(x == 1 for x in outgoing)
    assert result.mass == 1
    return Version(arena, result), objective


def cdf_merge(versions: Sequence[Version], *,
              input_weights: Sequence[int | Fraction] | None = None,
              rank_weights: Sequence[int | Fraction] | None = None,
              quantile: int | Fraction = Q(1, 2),
              stats: Stats | None = None) -> Version:
    """Construct a normalized persistent CDF quantile or ordered weighted mean."""
    version, _ = _merge_impl(versions, input_weights=input_weights,
                             rank_weights=rank_weights, quantile=quantile, stats=stats)
    return version


@dataclass(frozen=True)
class MergeResult:
    version: Version
    pinball_objective: Fraction
    quantile: Fraction

    @property
    def wasserstein_objective(self) -> Fraction:
        """Importance weights sum to one in this reported objective."""
        if self.quantile != Q(1, 2):
            raise ValueError("The W1-median objective requires quantile 1/2.")
        return 2 * self.pinball_objective


def cdf_merge_with_objective(versions: Sequence[Version], *,
                             input_weights: Sequence[int | Fraction] | None = None,
                             quantile: int | Fraction = Q(1, 2),
                             stats: Stats | None = None) -> MergeResult:
    """Construct the quantile and its minimum normalized pinball objective.

    At quantile 1/2, twice this value is the weighted W1-median objective.
    The extra computation uses the same traversal and complexity bound.
    """
    version, objective = _merge_impl(versions, input_weights=input_weights,
                                     quantile=quantile, stats=stats,
                                     compute_objective=True)
    return MergeResult(version, objective, rational(quantile))


def validate(version: Version) -> dict[str, int]:
    """Linear structural audit for tests; not a query used by the algorithm."""
    seen: set[int] = set()
    internals = leaves = 0

    def rec(handle: Handle) -> None:
        nonlocal internals, leaves
        assert handle.scale >= 0
        node = handle.core
        if id(node) in seen:
            return
        seen.add(id(node))
        if node.hi - node.lo == 1:
            leaves += 1
            assert node is version.arena._leaves[node.lo]
            assert node.mass == 1
            return
        internals += 1
        assert node.left is not None and node.right is not None
        assert node.left.core.lo == node.lo
        assert node.left.core.hi == node.right.core.lo
        assert node.right.core.hi == node.hi
        assert node.mass == node.left.mass + node.right.mass
        assert node.first_moment == (
            node.left.scale * node.left.core.first_moment +
            node.right.scale * node.right.core.first_moment)
        rec(node.left)
        rec(node.right)

    rec(version.root)
    assert len(version.materialize()) == version.arena.n
    return {"cores": len(seen), "internals": internals, "leaves": leaves}
