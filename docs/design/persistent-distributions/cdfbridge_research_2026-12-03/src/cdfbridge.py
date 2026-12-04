"""CDFBridge: exact comparisons of persistent one-dimensional distributions.

The implementation uses only the Python standard library.  Every stored scalar
is a Fraction; the complexity claims count scalar operations, not bit work.
The coordinate arena is fixed.  Versions are immutable and may be branched.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Iterator


Scalar = int | Fraction
ZERO = Fraction(0)
ONE = Fraction(1)


def _rational(value: Scalar) -> Fraction:
    if not isinstance(value, (int, Fraction)):
        raise TypeError("use an integer or Fraction, not an inexact scalar")
    return Fraction(value)


def _nonnegative(value: Scalar) -> Fraction:
    result = _rational(value)
    if result < 0:
        raise ValueError("weights and scale factors must be nonnegative")
    return result


@dataclass(frozen=True, slots=True, eq=False)
class Core:
    """Immutable body of a subtree, without an enclosing scale factor."""

    lo: int
    hi: int
    mass: Fraction
    gap: Fraction
    first: Fraction
    second: Fraction
    left: Handle | None = None
    right: Handle | None = None


@dataclass(frozen=True, slots=True, eq=False)
class Handle:
    """One scalar and one body pointer; scalar wrappers never form a chain."""

    factor: Fraction
    core: Core

    @property
    def mass(self) -> Fraction:
        return self.factor * self.core.mass

    @property
    def first(self) -> Fraction:
        return self.factor * self.core.first

    @property
    def second(self) -> Fraction:
        return self.factor * self.factor * self.core.second


def _scaled(handle: Handle, factor: Fraction) -> Handle:
    if factor == 1:
        return handle
    return Handle(handle.factor * factor, handle.core)


def _children(handle: Handle) -> tuple[Handle, Handle]:
    core = handle.core
    if core.left is None or core.right is None:
        raise ValueError("a leaf has no children")
    return _scaled(core.left, handle.factor), _scaled(core.right, handle.factor)


class Arena:
    """Fixed coordinates and permanent unit leaves shared by all versions.

    The only mutable field is an allocation counter. It is diagnostic metadata
    and does not influence answers or the immutable version graph.
    """

    def __init__(self, coordinates: Iterable[Scalar]):
        coords = tuple(_rational(x) for x in coordinates)
        if not coords:
            raise ValueError("at least one coordinate is required")
        if any(a >= b for a, b in zip(coords, coords[1:])):
            raise ValueError("coordinates must be strictly increasing")
        self.coordinates = coords
        self.n = len(coords)
        gaps = tuple(b - a for a, b in zip(coords, coords[1:])) + (ZERO,)
        self.leaves = tuple(
            Core(i, i + 1, ONE, gap, gap, gap)
            for i, gap in enumerate(gaps)
        )
        self.core_allocations = self.n

    def _join(self, left: Handle, right: Handle) -> Handle:
        if left.core.hi != right.core.lo:
            raise ValueError("only adjacent aligned children may be joined")
        lm = left.mass
        core = Core(
            left.core.lo,
            right.core.hi,
            lm + right.mass,
            left.core.gap + right.core.gap,
            left.first + right.first + lm * right.core.gap,
            left.second + right.second
            + 2 * lm * right.first + lm * lm * right.core.gap,
            left,
            right,
        )
        self.core_allocations += 1
        return Handle(ONE, core)

    def build(self, weights: Iterable[Scalar]) -> Version:
        values = tuple(_nonnegative(w) for w in weights)
        if len(values) != self.n:
            raise ValueError("one weight is required for every coordinate")

        def build_interval(lo: int, hi: int) -> Handle:
            if hi - lo == 1:
                return Handle(values[lo], self.leaves[lo])
            mid = (lo + hi) // 2
            return self._join(build_interval(lo, mid), build_interval(mid, hi))

        return Version(self, build_interval(0, self.n))

    def _check_index(self, index: int) -> None:
        if not isinstance(index, int) or not 0 <= index < self.n:
            raise IndexError("coordinate index out of bounds")

    def _check_range(self, lo: int, hi: int) -> None:
        if (
            not isinstance(lo, int)
            or not isinstance(hi, int)
            or not 0 <= lo <= hi <= self.n
        ):
            raise IndexError("invalid half-open coordinate interval")


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    arena: Arena
    root: Handle

    @property
    def total(self) -> Fraction:
        return self.root.mass

    def fork(self) -> Version:
        return self

    def global_scale(self, factor: Scalar) -> Version:
        scale = _nonnegative(factor)
        if scale == 1:
            return self
        return Version(self.arena, _scaled(self.root, scale))

    def value(self, index: int) -> Fraction:
        self.arena._check_index(index)
        handle = self.root
        while handle.core.hi - handle.core.lo > 1:
            left, right = _children(handle)
            handle = left if index < left.core.hi else right
        return handle.mass

    def assign(self, index: int, weight: Scalar) -> Version:
        self.arena._check_index(index)
        value = _nonnegative(weight)

        def change(handle: Handle) -> Handle:
            core = handle.core
            if core.hi - core.lo == 1:
                return Handle(value, self.arena.leaves[index])
            left, right = _children(handle)
            if index < left.core.hi:
                left = change(left)
            else:
                right = change(right)
            return self.arena._join(left, right)

        return Version(self.arena, change(self.root))

    def scale(self, lo: int, hi: int, factor: Scalar) -> Version:
        self.arena._check_range(lo, hi)
        scale = _nonnegative(factor)
        if lo == hi or scale == 1:
            return self

        def change(handle: Handle) -> Handle:
            core = handle.core
            if hi <= core.lo or core.hi <= lo:
                return handle
            if lo <= core.lo and core.hi <= hi:
                return _scaled(handle, scale)
            left, right = _children(handle)
            return self.arena._join(change(left), change(right))

        return Version(self.arena, change(self.root))

    def range_mass(self, lo: int, hi: int) -> Fraction:
        self.arena._check_range(lo, hi)

        def visit(handle: Handle) -> Fraction:
            core = handle.core
            if hi <= core.lo or core.hi <= lo:
                return ZERO
            if lo <= core.lo and core.hi <= hi:
                return handle.mass
            left, right = _children(handle)
            return visit(left) + visit(right)

        if lo == hi:
            return ZERO
        return visit(self.root)

    def prefix_mass(self, hi: int) -> Fraction:
        return self.range_mass(0, hi)

    def weights(self) -> tuple[Fraction, ...]:
        """Materialize raw weights in linear time; excluded from fast queries."""
        def visit(handle: Handle) -> Iterator[Fraction]:
            if handle.core.hi - handle.core.lo == 1:
                yield handle.mass
                return
            left, right = _children(handle)
            yield from visit(left)
            yield from visit(right)

        return tuple(visit(self.root))


@dataclass(slots=True)
class Work:
    synchronization_visits: int = 0
    proportional_blocks: int = 0
    both_zero_blocks: int = 0
    crossing_blocks: int = 0
    crossing_visits: int = 0
    crossing_internal_nodes: int = 0
    maximum_depth: int = 0

    @property
    def total_visits(self) -> int:
        # Crossing roots are also counted as synchronization terminal nodes.
        # This deliberate double count is a simple upper bound on tree work.
        return self.synchronization_visits + self.crossing_visits


@dataclass(frozen=True, slots=True)
class Comparison:
    wasserstein1: Fraction
    kolmogorov_smirnov: Fraction
    cdf_squared_l2: Fraction
    total_variation: Fraction
    signed_cdf_area: Fraction
    minimum_integrated_cdf_difference: Fraction
    maximum_integrated_cdf_difference: Fraction
    minimum_cdf_difference: Fraction
    maximum_cdf_difference: Fraction
    final_cdf_difference: Fraction
    work: Work

    @property
    def p_stochastically_le_q(self) -> bool:
        """First-order dominance in value: X from P is no larger than Y from Q."""
        return self.minimum_cdf_difference >= 0

    @property
    def q_stochastically_le_p(self) -> bool:
        return self.maximum_cdf_difference <= 0

    @property
    def mean_p_minus_q(self) -> Fraction:
        return -self.signed_cdf_area

    @property
    def minimum_stop_loss_difference(self) -> Fraction:
        """Minimum over t of E_P[(X-t)+] minus E_Q[(Y-t)+]."""
        return self.mean_p_minus_q + self.minimum_integrated_cdf_difference

    @property
    def maximum_stop_loss_difference(self) -> Fraction:
        return self.mean_p_minus_q + self.maximum_integrated_cdf_difference

    @property
    def p_increasing_convex_le_q(self) -> bool:
        return self.maximum_stop_loss_difference <= 0

    @property
    def q_increasing_convex_le_p(self) -> bool:
        return self.minimum_stop_loss_difference >= 0

    @property
    def p_convex_le_q(self) -> bool:
        return self.mean_p_minus_q == 0 and self.p_increasing_convex_le_q

    @property
    def q_convex_le_p(self) -> bool:
        return self.mean_p_minus_q == 0 and self.q_increasing_convex_le_p


def compare(p: Version, q: Version) -> Comparison:
    """Compare any two positive-total versions from the same coordinate arena.

    W1 is integral |F_P-F_Q| dx; cdf_squared_l2 is integral (F_P-F_Q)^2 dx.
    The latter is a CDF discrepancy and is NOT squared Wasserstein-2 distance.
    Both zero blocks contribute their physical length times the current loss.
    No persistent cores are allocated by this query.
    """
    if p.arena is not q.arena:
        raise ValueError("versions must use the same coordinate arena")
    if p.total <= 0 or q.total <= 0:
        raise ValueError("distribution comparisons require two positive totals")
    work = Work()
    w1 = ZERO
    squared = ZERO
    variation = ZERO
    signed = ZERO
    integrated_low = ZERO
    integrated_high = ZERO
    low = ZERO
    high = ZERO

    def cross(
        core: Core, delta: Fraction, incoming: Fraction, depth: int
    ) -> tuple[Fraction, Fraction, Fraction, Fraction]:
        """Return absolute area, signed area, and integrated-CDF extrema."""
        work.crossing_visits += 1
        work.maximum_depth = max(work.maximum_depth, depth)
        outgoing = incoming + delta * core.mass
        area = incoming * core.gap + delta * core.first
        if incoming * outgoing >= 0:
            return abs(area), area, min(ZERO, area), max(ZERO, area)
        if core.hi - core.lo == 1:
            # The local cumulative function jumps at the leaf coordinate;
            # its outgoing value occupies the entire following physical gap.
            return abs(outgoing) * core.gap, area, min(ZERO, area), max(ZERO, area)
        work.crossing_internal_nodes += 1
        assert core.left is not None and core.right is not None
        left_delta = delta * core.left.factor
        middle = incoming + left_delta * core.left.core.mass
        wa, aa, mina, maxa = cross(core.left.core, left_delta, incoming, depth + 1)
        wb, ab, minb, maxb = cross(
            core.right.core, delta * core.right.factor, middle, depth + 1
        )
        return wa + wb, aa + ab, min(mina, aa + minb), max(maxa, aa + maxb)

    def terminal(
        core: Core, delta: Fraction, incoming: Fraction, depth: int
    ) -> Fraction:
        nonlocal w1, squared, variation, signed, low, high, integrated_low, integrated_high
        work.proportional_blocks += 1
        outgoing = incoming + delta * core.mass
        variation += abs(delta) * core.mass / 2
        area = incoming * core.gap + delta * core.first
        squared += (
            incoming * incoming * core.gap
            + 2 * incoming * delta * core.first
            + delta * delta * core.second
        )
        low = min(low, incoming, outgoing)
        high = max(high, incoming, outgoing)
        if incoming * outgoing < 0:
            work.crossing_blocks += 1
            local_w1, local_area, local_low, local_high = cross(
                core, delta, incoming, depth
            )
            assert local_area == area
        else:
            local_w1 = abs(area)
            local_low, local_high = min(ZERO, area), max(ZERO, area)
        w1 += local_w1
        integrated_low = min(integrated_low, signed + local_low)
        integrated_high = max(integrated_high, signed + local_high)
        signed += area
        return outgoing

    def synchronize(
        ph: Handle, qh: Handle, incoming: Fraction, depth: int
    ) -> Fraction:
        work.synchronization_visits += 1
        work.maximum_depth = max(work.maximum_depth, depth)
        pm, qm = ph.mass, qh.mass
        if pm == 0 and qm == 0:
            work.both_zero_blocks += 1
            return terminal(ph.core, ZERO, incoming, depth)
        if ph.core is qh.core:
            return terminal(ph.core, ph.factor - qh.factor, incoming, depth)
        if pm == 0:
            return terminal(qh.core, -qh.factor, incoming, depth)
        if qm == 0:
            return terminal(ph.core, ph.factor, incoming, depth)
        pl, pr = _children(ph)
        ql, qr = _children(qh)
        middle = synchronize(pl, ql, incoming, depth + 1)
        return synchronize(pr, qr, middle, depth + 1)

    final = synchronize(
        _scaled(p.root, ONE / p.total),
        _scaled(q.root, ONE / q.total),
        ZERO,
        0,
    )
    if final != 0:
        raise AssertionError("normalization invariant was violated")
    if w1 < 0 or squared < 0:
        raise AssertionError("a nonnegative distance became negative")
    return Comparison(
        w1, max(-low, high), squared, variation, signed, integrated_low, integrated_high,
        low, high, final, work
    )


def eager_compare(
    coordinates: Iterable[Scalar], p_weights: Iterable[Scalar], q_weights: Iterable[Scalar]
) -> dict[str, Fraction]:
    """Independent linear oracle, useful for validation and small workloads."""
    x = tuple(_rational(v) for v in coordinates)
    p = tuple(_nonnegative(v) for v in p_weights)
    q = tuple(_nonnegative(v) for v in q_weights)
    if not x or len(x) != len(p) or len(x) != len(q):
        raise ValueError("coordinate and weight lengths must agree and be nonzero")
    if any(a >= b for a, b in zip(x, x[1:])):
        raise ValueError("coordinates must be strictly increasing")
    pt, qt = sum(p), sum(q)
    if pt <= 0 or qt <= 0:
        raise ValueError("positive totals are required")
    delta = ZERO
    w1 = ZERO
    squared = ZERO
    variation = sum(abs(pw / pt - qw / qt) for pw, qw in zip(p, q)) / 2
    signed = ZERO
    integrated_low = ZERO
    integrated_high = ZERO
    low = ZERO
    high = ZERO
    for i in range(len(x)):
        delta += p[i] / pt - q[i] / qt
        low = min(low, delta)
        high = max(high, delta)
        gap = x[i + 1] - x[i] if i + 1 < len(x) else ZERO
        w1 += abs(delta) * gap
        squared += delta * delta * gap
        signed += delta * gap
        integrated_low = min(integrated_low, signed)
        integrated_high = max(integrated_high, signed)
    return {
        "wasserstein1": w1,
        "kolmogorov_smirnov": max(-low, high),
        "cdf_squared_l2": squared,
        "total_variation": variation,
        "signed_cdf_area": signed,
        "minimum_integrated_cdf_difference": integrated_low,
        "maximum_integrated_cdf_difference": integrated_high,
        "minimum_cdf_difference": low,
        "maximum_cdf_difference": high,
        "final_cdf_difference": delta,
    }


def validate(version: Version) -> None:
    """Recursively check immutable metadata; intended only for tests."""
    def visit(handle: Handle) -> tuple[Fraction, Fraction, Fraction, Fraction]:
        if handle.factor < 0:
            raise AssertionError("negative handle factor")
        core = handle.core
        if core.hi - core.lo == 1:
            assert core is version.arena.leaves[core.lo]
            assert core.mass == 1
            assert core.first == core.gap == core.second
        else:
            assert core.left is not None and core.right is not None
            lm, lg, lh, ls = visit(core.left)
            rm, rg, rh, rs = visit(core.right)
            assert core.left.core.lo == core.lo
            assert core.right.core.hi == core.hi
            assert core.left.core.hi == core.right.core.lo
            assert core.mass == lm + rm
            assert core.gap == lg + rg
            assert core.first == lh + rh + lm * rg
            assert core.second == ls + rs + 2 * lm * rh + lm * lm * rg
        return handle.mass, core.gap, handle.first, handle.second

    visit(version.root)


if __name__ == "__main__":
    arena = Arena([0, 1, 4, 10])
    original = arena.build([1, 2, 3, 4])
    scenario = original.scale(1, 3, Fraction(3, 2)).assign(3, 2)
    result = compare(original, scenario)
    print("Wasserstein-1:", result.wasserstein1)
    print("Kolmogorov-Smirnov:", result.kolmogorov_smirnov)
    print("Squared CDF L2:", result.cdf_squared_l2)
    print("Structural visits:", result.work.total_visits)
