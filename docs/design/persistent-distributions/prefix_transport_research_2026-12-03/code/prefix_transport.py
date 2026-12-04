"""Exact persistent one-dimensional distribution comparisons.

The implementation uses immutable tree cores and separate nonnegative scale
handles.  Fractions are intentional: the research model counts arithmetic
operations, whereas this Python implementation also pays integer bit costs.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Iterator, Optional, Union

Rational = Union[int, Fraction]
Q = Fraction


def _rational(value: Rational) -> Fraction:
    if not isinstance(value, (int, Fraction)):
        raise TypeError("Use integers or fractions.Fraction for exact arithmetic")
    return Fraction(value)


def _sign(value: Fraction) -> int:
    return (value > 0) - (value < 0)


@dataclass(frozen=True, slots=True, eq=False)
class _Core:
    lo: int
    hi: int
    left: Optional["_Handle"]
    right: Optional["_Handle"]
    weight: Fraction
    gap: Fraction
    moment1: Fraction
    moment2: Fraction


@dataclass(frozen=True, slots=True, eq=False)
class _Handle:
    core: _Core
    scale: Fraction

    @property
    def weight(self) -> Fraction:
        return self.scale * self.core.weight

    @property
    def moment1(self) -> Fraction:
        return self.scale * self.core.moment1

    @property
    def moment2(self) -> Fraction:
        return self.scale * self.scale * self.core.moment2


@dataclass(frozen=True, slots=True)
class UpdateStats:
    """Allocations include temporary handles, not just retained cells."""

    visited_nodes: int = 0
    new_cores: int = 0
    new_handles: int = 0


@dataclass(slots=True)
class _UpdateCounter:
    visited_nodes: int = 0
    new_cores: int = 0
    new_handles: int = 0

    def freeze(self) -> UpdateStats:
        return UpdateStats(self.visited_nodes, self.new_cores, self.new_handles)


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    """An immutable version. Its owner fixes coordinates and the tree shape."""

    owner: "PrefixTransport"
    _root: _Handle
    update_stats: UpdateStats

    @property
    def total(self) -> Fraction:
        return self._root.weight


@dataclass(frozen=True, slots=True)
class DualRun:
    """Constant potential slope on gaps with start <= i < stop.

    Gap i means [coordinates[i], coordinates[i+1]].  Slopes at zero CDF
    difference may be either neighboring sign; this is an exact dual
    subgradient certificate and avoids scanning a plateau of zeroes.
    """

    start: int
    stop: int
    slope: int


@dataclass(frozen=True, slots=True)
class CompareStats:
    synchronized_visits: int
    frontier_nodes: int
    shared_core_frontiers: int
    zero_side_frontiers: int
    leaf_frontiers: int
    crossing_profiles: int
    crossing_visits: int


@dataclass(slots=True)
class _CompareCounter:
    synchronized_visits: int = 0
    frontier_nodes: int = 0
    shared_core_frontiers: int = 0
    zero_side_frontiers: int = 0
    leaf_frontiers: int = 0
    crossing_profiles: int = 0
    crossing_visits: int = 0

    def freeze(self) -> CompareStats:
        return CompareStats(
            self.synchronized_visits, self.frontier_nodes,
            self.shared_core_frontiers, self.zero_side_frontiers,
            self.leaf_frontiers, self.crossing_profiles, self.crossing_visits,
        )


@dataclass(frozen=True, slots=True)
class Comparison:
    w1: Fraction
    ks: Fraction
    cdf_l2: Fraction
    energy_squared: Fraction
    signed_cdf_integral: Fraction
    independent_cross_abs: Fraction
    self_abs_a: Fraction
    self_abs_b: Fraction
    certificate: Optional[tuple[DualRun, ...]]
    stats: CompareStats


class PrefixTransport:
    """Fixed coordinates; arbitrary persistent nonnegative weight vectors.

    Public intervals are half-open. ``scale(v, l, r, t)`` multiplies weights
    l through r-1 by t, and ``copy_range(dst, src, l, r)`` replaces the same
    coordinates of dst by those of src. Every historical version can branch.
    """

    def __init__(self, coordinates: Iterable[Rational]):
        self.coordinates = tuple(_rational(x) for x in coordinates)
        self.n = len(self.coordinates)
        if not self.n:
            raise ValueError("At least one coordinate is required")
        if any(a >= b for a, b in zip(self.coordinates, self.coordinates[1:])):
            raise ValueError("Coordinates must be strictly increasing")
        self.gaps = tuple(
            b - a for a, b in zip(self.coordinates, self.coordinates[1:])
        ) + (Q(0),)

    def _check_version(self, version: Version) -> None:
        if not isinstance(version, Version) or version.owner is not self:
            raise ValueError("Versions must belong to this coordinate index")

    def _check_range(self, lo: int, hi: int) -> None:
        if not isinstance(lo, int) or not isinstance(hi, int):
            raise TypeError("Interval bounds must be integers")
        if not 0 <= lo <= hi <= self.n:
            raise IndexError("Invalid half-open interval")

    @staticmethod
    def _new_handle(core: _Core, scale: Fraction,
                    stats: _UpdateCounter) -> _Handle:
        stats.new_handles += 1
        return _Handle(core, scale)

    def _scaled(self, handle: _Handle, scale: Fraction,
                stats: _UpdateCounter) -> _Handle:
        new_scale = handle.scale * scale
        if new_scale == handle.scale:
            return handle
        return self._new_handle(handle.core, new_scale, stats)

    def _leaf(self, i: int, weight: Fraction,
              stats: _UpdateCounter) -> _Handle:
        gap = self.gaps[i]
        core = _Core(i, i + 1, None, None, weight, gap,
                     gap * weight, gap * weight * weight)
        stats.new_cores += 1
        return self._new_handle(core, Q(1), stats)

    def _join(self, left: _Handle, right: _Handle,
              stats: _UpdateCounter) -> _Handle:
        assert left.core.hi == right.core.lo
        wl, wr = left.weight, right.weight
        gl, gr = left.core.gap, right.core.gap
        m1l, m1r = left.moment1, right.moment1
        m2 = (left.moment2 + right.moment2 +
              2 * wl * m1r + wl * wl * gr)
        core = _Core(left.core.lo, right.core.hi, left, right,
                     wl + wr, gl + gr, m1l + m1r + wl * gr, m2)
        stats.new_cores += 1
        return self._new_handle(core, Q(1), stats)

    def _children(self, handle: _Handle,
                  stats: _UpdateCounter) -> tuple[_Handle, _Handle]:
        core = handle.core
        assert core.left is not None and core.right is not None
        return (self._scaled(core.left, handle.scale, stats),
                self._scaled(core.right, handle.scale, stats))

    def build(self, weights: Iterable[Rational]) -> Version:
        ws = tuple(_rational(w) for w in weights)
        if len(ws) != self.n:
            raise ValueError("Weight and coordinate counts differ")
        if any(w < 0 for w in ws):
            raise ValueError("Weights must be nonnegative")
        stats = _UpdateCounter()

        def rec(lo: int, hi: int) -> _Handle:
            stats.visited_nodes += 1
            if hi - lo == 1:
                return self._leaf(lo, ws[lo], stats)
            mid = (lo + hi) // 2
            return self._join(rec(lo, mid), rec(mid, hi), stats)

        return Version(self, rec(0, self.n), stats.freeze())

    def get(self, version: Version, i: int) -> Fraction:
        self._check_version(version)
        if not isinstance(i, int) or not 0 <= i < self.n:
            raise IndexError("Invalid coordinate index")
        handle = version._root
        scale = Q(1)
        while True:
            scale *= handle.scale
            core = handle.core
            if core.hi - core.lo == 1:
                return scale * core.weight
            assert core.left is not None and core.right is not None
            handle = core.left if i < core.left.core.hi else core.right

    def values(self, version: Version) -> tuple[Fraction, ...]:
        self._check_version(version)

        def rec(handle: _Handle, scale: Fraction) -> Iterator[Fraction]:
            scale *= handle.scale
            core = handle.core
            if core.hi - core.lo == 1:
                yield scale * core.weight
            else:
                assert core.left is not None and core.right is not None
                yield from rec(core.left, scale)
                yield from rec(core.right, scale)

        return tuple(rec(version._root, Q(1)))

    def prefix_mass(self, version: Version, stop: int) -> Fraction:
        """Unnormalized mass on [0, stop), without allocating version nodes."""
        self._check_version(version)
        self._check_range(0, stop)

        def rec(handle: _Handle, scale: Fraction) -> Fraction:
            core = handle.core
            if stop <= core.lo:
                return Q(0)
            if core.hi <= stop:
                return scale * handle.weight
            assert core.left is not None and core.right is not None
            scale *= handle.scale
            if stop <= core.left.core.hi:
                return rec(core.left, scale)
            return scale * core.left.weight + rec(core.right, scale)

        return rec(version._root, Q(1))

    def range_mass(self, version: Version, lo: int, hi: int) -> Fraction:
        """Unnormalized mass on [lo, hi), without allocating version nodes."""
        self._check_version(version)
        self._check_range(lo, hi)
        return self.prefix_mass(version, hi) - self.prefix_mass(version, lo)

    def assign(self, version: Version, i: int, weight: Rational) -> Version:
        self._check_version(version)
        weight = _rational(weight)
        if weight < 0:
            raise ValueError("Weights must be nonnegative")
        old = self.get(version, i)
        if old == weight:
            return Version(self, version._root, UpdateStats())
        stats = _UpdateCounter()

        def rec(handle: _Handle) -> _Handle:
            stats.visited_nodes += 1
            if handle.core.hi - handle.core.lo == 1:
                return self._leaf(i, weight, stats)
            left, right = self._children(handle, stats)
            if i < left.core.hi:
                left = rec(left)
            else:
                right = rec(right)
            return self._join(left, right, stats)

        return Version(self, rec(version._root), stats.freeze())

    def scale(self, version: Version, lo: int, hi: int,
              multiplier: Rational) -> Version:
        self._check_version(version)
        self._check_range(lo, hi)
        multiplier = _rational(multiplier)
        if multiplier < 0:
            raise ValueError("Multipliers must be nonnegative")
        if lo == hi or multiplier == 1:
            return Version(self, version._root, UpdateStats())
        stats = _UpdateCounter()

        def rec(handle: _Handle) -> _Handle:
            stats.visited_nodes += 1
            core = handle.core
            if hi <= core.lo or core.hi <= lo:
                return handle
            if lo <= core.lo and core.hi <= hi:
                return self._scaled(handle, multiplier, stats)
            left, right = self._children(handle, stats)
            return self._join(rec(left), rec(right), stats)

        return Version(self, rec(version._root), stats.freeze())

    def copy_range(self, destination: Version, source: Version,
                   lo: int, hi: int) -> Version:
        self._check_version(destination)
        self._check_version(source)
        self._check_range(lo, hi)
        if lo == hi or destination._root is source._root:
            return Version(self, destination._root, UpdateStats())
        stats = _UpdateCounter()

        def rec(dst: _Handle, src: _Handle) -> _Handle:
            stats.visited_nodes += 1
            core = dst.core
            if hi <= core.lo or core.hi <= lo:
                return dst
            if lo <= core.lo and core.hi <= hi:
                return src
            dl, dr = self._children(dst, stats)
            sl, sr = self._children(src, stats)
            return self._join(rec(dl, sl), rec(dr, sr), stats)

        return Version(self, rec(destination._root, source._root), stats.freeze())

    def compare(self, a: Version, b: Version,
                certificate: bool = True) -> Comparison:
        self._check_version(a)
        self._check_version(b)
        wa, wb = a.total, b.total
        if wa <= 0 or wb <= 0:
            raise ValueError("Comparisons require two strictly positive totals")
        stats = _CompareCounter()
        runs: list[DualRun] = []
        w1 = Q(0)
        ks = Q(0)
        l2 = Q(0)
        signed = Q(0)

        def emit(lo: int, hi: int, sign: int) -> None:
            if not certificate:
                return
            hi = min(hi, self.n - 1)
            if lo >= hi:
                return
            slope = -sign
            if runs and runs[-1].stop == lo and runs[-1].slope == slope:
                previous = runs[-1]
                runs[-1] = DualRun(previous.start, hi, slope)
            else:
                runs.append(DualRun(lo, hi, slope))

        def absolute_profile(core: _Core, alpha: Fraction,
                             incoming: Fraction, searching: bool) -> Fraction:
            """Integral of |incoming + alpha * local prefix|.

            Nonnegative local weights make this profile monotone.  When it
            straddles zero, at most one child straddles zero strictly; other
            children use their complete first moment in constant time.
            """
            if searching:
                stats.crossing_visits += 1
            outgoing = incoming + alpha * core.weight
            integral = core.gap * incoming + alpha * core.moment1
            if incoming >= 0 and outgoing >= 0:
                emit(core.lo, core.hi, 0 if incoming == outgoing == 0 else 1)
                return integral
            if incoming <= 0 and outgoing <= 0:
                emit(core.lo, core.hi, 0 if incoming == outgoing == 0 else -1)
                return -integral
            if core.hi - core.lo == 1:
                emit(core.lo, core.hi, _sign(outgoing))
                return core.gap * abs(outgoing)
            assert core.left is not None and core.right is not None
            left, right = core.left, core.right
            middle = incoming + alpha * left.weight
            return (
                absolute_profile(left.core, alpha * left.scale, incoming, True)
                + absolute_profile(right.core, alpha * right.scale, middle, True)
            )

        def terminal(core: _Core, alpha: Fraction,
                     incoming: Fraction) -> Fraction:
            nonlocal w1, ks, l2, signed
            outgoing = incoming + alpha * core.weight
            ks = max(ks, abs(incoming), abs(outgoing))
            signed += core.gap * incoming + alpha * core.moment1
            l2 += (core.gap * incoming * incoming +
                   2 * incoming * alpha * core.moment1 +
                   alpha * alpha * core.moment2)
            crossing = incoming * outgoing < 0
            stats.crossing_profiles += int(crossing)
            w1 += absolute_profile(core, alpha, incoming, crossing)
            return outgoing

        def rec(ha: _Handle, hb: _Handle, sa: Fraction, sb: Fraction,
                incoming: Fraction) -> Fraction:
            nonlocal w1, ks, l2, signed
            stats.synchronized_visits += 1
            ca, cb = ha.core, hb.core
            aa, bb = sa * ha.scale, sb * hb.scale
            if ca is cb:
                stats.frontier_nodes += 1
                stats.shared_core_frontiers += 1
                return terminal(ca, aa - bb, incoming)
            if aa * ca.weight == 0:
                stats.frontier_nodes += 1
                stats.zero_side_frontiers += 1
                return terminal(cb, -bb, incoming)
            if bb * cb.weight == 0:
                stats.frontier_nodes += 1
                stats.zero_side_frontiers += 1
                return terminal(ca, aa, incoming)
            if ca.hi - ca.lo == 1:
                stats.frontier_nodes += 1
                stats.leaf_frontiers += 1
                outgoing = incoming + aa * ca.weight - bb * cb.weight
                ks = max(ks, abs(incoming), abs(outgoing))
                signed += ca.gap * outgoing
                l2 += ca.gap * outgoing * outgoing
                w1 += ca.gap * abs(outgoing)
                emit(ca.lo, ca.hi, _sign(outgoing))
                return outgoing
            assert ca.left is not None and ca.right is not None
            assert cb.left is not None and cb.right is not None
            middle = rec(ca.left, cb.left, aa, bb, incoming)
            return rec(ca.right, cb.right, aa, bb, middle)

        outgoing = rec(a._root, b._root, 1 / wa, 1 / wb, Q(0))
        assert outgoing == 0, "Normalized cumulative masses must agree at the end"
        self_a = 2 * (wa * a._root.moment1 - a._root.moment2) / (wa * wa)
        self_b = 2 * (wb * b._root.moment1 - b._root.moment2) / (wb * wb)
        cross = l2 + (self_a + self_b) / 2
        return Comparison(w1, ks, l2, 2 * l2, signed, cross, self_a, self_b,
                          tuple(runs) if certificate else None, stats.freeze())

    def validate(self, version: Version) -> None:
        """Expensive diagnostic invariant check; excluded from operation costs."""
        self._check_version(version)
        seen: set[int] = set()

        def rec(handle: _Handle) -> None:
            assert handle.scale >= 0
            core = handle.core
            if id(core) in seen:
                return
            seen.add(id(core))
            assert core.weight >= 0
            assert core.gap == sum(self.gaps[core.lo:core.hi], Q(0))
            if core.hi - core.lo == 1:
                assert core.left is None and core.right is None
                assert core.moment1 == core.gap * core.weight
                assert core.moment2 == core.gap * core.weight * core.weight
            else:
                left, right = core.left, core.right
                assert left is not None and right is not None
                mid = (core.lo + core.hi) // 2
                assert (left.core.lo, left.core.hi) == (core.lo, mid)
                assert (right.core.lo, right.core.hi) == (mid, core.hi)
                rec(left)
                rec(right)
                assert core.weight == left.weight + right.weight
                assert core.moment1 == (left.moment1 + right.moment1 +
                                        left.weight * right.core.gap)
                assert core.moment2 == (left.moment2 + right.moment2 +
                                        2 * left.weight * right.moment1 +
                                        left.weight * left.weight * right.core.gap)

        rec(version._root)
        values = self.values(version)
        prefix = Q(0)
        m1 = Q(0)
        m2 = Q(0)
        for w, gap in zip(values, self.gaps):
            prefix += w
            m1 += gap * prefix
            m2 += gap * prefix * prefix
        assert version.total == prefix
        assert version._root.moment1 == m1
        assert version._root.moment2 == m2


def brute_compare(coordinates: Iterable[Rational], a: Iterable[Rational],
                  b: Iterable[Rational]) -> dict[str, Fraction]:
    """Independent full-scan oracle, with direct pairwise expectation checks."""
    xs = tuple(_rational(x) for x in coordinates)
    aa, bb = tuple(map(_rational, a)), tuple(map(_rational, b))
    if len(xs) != len(aa) or len(xs) != len(bb) or not xs:
        raise ValueError("Nonempty arrays of equal lengths are required")
    wa, wb = sum(aa, Q(0)), sum(bb, Q(0))
    if wa <= 0 or wb <= 0:
        raise ValueError("Positive total masses are required")
    pa, pb = [x / wa for x in aa], [x / wb for x in bb]
    w1 = ks = l2 = signed = Q(0)
    d = Q(0)
    for i, (p, q) in enumerate(zip(pa, pb)):
        d += p - q
        gap = xs[i + 1] - xs[i] if i + 1 < len(xs) else Q(0)
        w1 += gap * abs(d)
        ks = max(ks, abs(d))
        l2 += gap * d * d
        signed += gap * d
    cross = self_a = self_b = Q(0)
    for i in range(len(xs)):
        for j in range(len(xs)):
            distance = abs(xs[i] - xs[j])
            cross += pa[i] * pb[j] * distance
            self_a += pa[i] * pa[j] * distance
            self_b += pb[i] * pb[j] * distance
    return dict(w1=w1, ks=ks, cdf_l2=l2, energy_squared=2 * l2,
                signed_cdf_integral=signed, independent_cross_abs=cross,
                self_abs_a=self_a, self_abs_b=self_b)


def verify_dual_certificate(index: PrefixTransport, a: Version, b: Version,
                           result: Comparison) -> Fraction:
    """Expand and verify the optimal dual potential independently in O(n+r)."""
    if result.certificate is None:
        raise ValueError("Comparison did not request a certificate")
    slopes = [None] * (index.n - 1)
    position = 0
    for run in result.certificate:
        assert run.start == position and run.start < run.stop <= index.n - 1
        assert -1 <= run.slope <= 1
        for i in range(run.start, run.stop):
            slopes[i] = run.slope
        position = run.stop
    assert position == index.n - 1
    aa, bb = index.values(a), index.values(b)
    wa, wb = sum(aa, Q(0)), sum(bb, Q(0))
    potential = objective = cdf = Q(0)
    for i in range(index.n):
        difference = aa[i] / wa - bb[i] / wb
        objective += potential * difference
        cdf += difference
        if i + 1 < index.n:
            slope = slopes[i]
            assert slope is not None
            assert slope * cdf == -abs(cdf)
            potential += slope * index.gaps[i]
    assert cdf == 0
    assert objective == result.w1
    return objective
