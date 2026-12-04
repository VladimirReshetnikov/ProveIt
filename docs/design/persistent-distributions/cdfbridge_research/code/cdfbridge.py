"""CDFBridge: exact geometry between persistent discrete distributions.

This research implementation uses immutable cores, separate scalar handles,
and fractions.Fraction.  Bounds count exact arithmetic operations and tree
work, not bit operations.  The standard library is the only dependency.
"""
from __future__ import annotations

from bisect import bisect_right
from dataclasses import asdict, dataclass, field
from fractions import Fraction
from typing import Iterable, Optional, Union

Rational = Union[int, Fraction]
ZERO = Fraction(0)
ONE = Fraction(1)


def _q(value: Rational) -> Fraction:
    if not isinstance(value, (int, Fraction)):
        raise TypeError("use int or Fraction for exact rational input")
    return Fraction(value)


@dataclass(slots=True)
class Counters:
    core_allocations: int = 0
    update_visits: int = 0
    query_visits: int = 0
    compare_visits: int = 0
    expanded: int = 0
    crossing_expansions: int = 0
    mismatched_expansions: int = 0
    certified_blocks: int = 0
    retained_blocks: int = 0


@dataclass(frozen=True, slots=True, eq=False)
class Geometry:
    lo: int
    hi: int
    x_left: Fraction
    x_right: Fraction
    length: Fraction
    left: Optional[Geometry] = None
    right: Optional[Geometry] = None


@dataclass(frozen=True, slots=True, eq=False)
class Core:
    geometry: Geometry
    mass: Fraction
    first: Fraction
    prefix_first: Fraction
    prefix_second: Fraction
    left: Optional[Handle] = None
    right: Optional[Handle] = None


@dataclass(frozen=True, slots=True, eq=False)
class Handle:
    scale: Fraction
    core: Core

    @property
    def mass(self) -> Fraction:
        return self.scale * self.core.mass

    @property
    def first(self) -> Fraction:
        return self.scale * self.core.first

    @property
    def prefix_first(self) -> Fraction:
        return self.scale * self.core.prefix_first

    @property
    def prefix_second(self) -> Fraction:
        return self.scale * self.scale * self.core.prefix_second


def _children(handle: Handle) -> tuple[Handle, Handle]:
    left, right = handle.core.left, handle.core.right
    assert left is not None and right is not None
    return (Handle(handle.scale * left.scale, left.core),
            Handle(handle.scale * right.scale, right.core))


def _join(g: Geometry, left: Handle, right: Handle,
          stats: Counters) -> Handle:
    """Concatenate adjacent cores with the prefix-moment monoid law."""
    m_left, m_right = left.mass, right.mass
    j_left, j_right = left.prefix_first, right.prefix_first
    length_right = right.core.geometry.length
    core = Core(
        g, m_left + m_right, left.first + right.first,
        j_left + j_right + m_left * length_right,
        left.prefix_second + right.prefix_second
        + 2 * m_left * j_right + m_left * m_left * length_right,
        left, right,
    )
    stats.core_allocations += 1
    return Handle(ONE, core)


class Arena:
    """A fixed ordered coordinate universe shared by all compatible versions."""

    __slots__ = ("coordinates", "n", "geometry", "leaf_cores")

    def __init__(self, coordinates: Iterable[Rational]):
        self.coordinates = tuple(_q(x) for x in coordinates)
        self.n = len(self.coordinates)
        if self.n == 0:
            raise ValueError("the coordinate universe must be nonempty")
        if any(a >= b for a, b in zip(self.coordinates, self.coordinates[1:])):
            raise ValueError("coordinates must be strictly increasing")
        leaf_cores: list[Optional[Core]] = [None] * self.n

        def geometry(lo: int, hi: int) -> Geometry:
            x_left = self.coordinates[lo]
            x_right = self.coordinates[hi] if hi < self.n else self.coordinates[-1]
            if hi - lo == 1:
                g = Geometry(lo, hi, x_left, x_right, x_right - x_left)
                leaf_cores[lo] = Core(g, ONE, x_left, g.length, g.length)
                return g
            mid = (lo + hi) // 2
            return Geometry(lo, hi, x_left, x_right, x_right - x_left,
                            geometry(lo, mid), geometry(mid, hi))

        self.geometry = geometry(0, self.n)
        self.leaf_cores = tuple(leaf_cores)

    def build(self, weights: Iterable[Rational], *,
              stats: Optional[Counters] = None) -> Version:
        values = tuple(_q(w) for w in weights)
        if len(values) != self.n:
            raise ValueError("one weight is required for each coordinate")
        if any(w < 0 for w in values):
            raise ValueError("weights must be nonnegative")
        stats = stats if stats is not None else Counters()

        def build(g: Geometry) -> Handle:
            if g.hi - g.lo == 1:
                leaf = self.leaf_cores[g.lo]
                assert leaf is not None
                return Handle(values[g.lo], leaf)
            assert g.left is not None and g.right is not None
            return _join(g, build(g.left), build(g.right), stats)

        return Version(self, build(self.geometry))


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    arena: Arena
    root: Handle

    @property
    def total(self) -> Fraction:
        return self.root.mass

    @property
    def first_moment(self) -> Fraction:
        return self.root.first

    @property
    def mean(self) -> Fraction:
        if self.total == 0:
            raise ValueError("a zero-total weight vector is not a probability law")
        return self.first_moment / self.total

    def scale_all(self, factor: Rational) -> Version:
        factor = _q(factor)
        if factor < 0:
            raise ValueError("scale must be nonnegative")
        if factor == 1:
            return self
        return Version(self.arena, Handle(self.root.scale * factor, self.root.core))

    def scale_interval(self, lo: int, hi: int, factor: Rational, *,
                       stats: Optional[Counters] = None) -> Version:
        self._range_check(lo, hi)
        factor = _q(factor)
        if factor < 0:
            raise ValueError("scale must be nonnegative")
        if lo == hi or factor == 1:
            return self
        if lo == 0 and hi == self.arena.n:
            return self.scale_all(factor)
        stats = stats if stats is not None else Counters()

        def update(handle: Handle) -> Handle:
            stats.update_visits += 1
            g = handle.core.geometry
            if hi <= g.lo or g.hi <= lo:
                return handle
            if lo <= g.lo and g.hi <= hi:
                return Handle(handle.scale * factor, handle.core)
            left, right = _children(handle)
            return _join(g, update(left), update(right), stats)

        return Version(self.arena, update(self.root))

    def point_assign(self, index: int, value: Rational, *,
                     stats: Optional[Counters] = None) -> Version:
        if not isinstance(index, int) or not 0 <= index < self.arena.n:
            raise IndexError("coordinate index out of range")
        value = _q(value)
        if value < 0:
            raise ValueError("weight must be nonnegative")
        stats = stats if stats is not None else Counters()

        def update(handle: Handle) -> Handle:
            stats.update_visits += 1
            g = handle.core.geometry
            if g.hi - g.lo == 1:
                leaf = self.arena.leaf_cores[index]
                assert leaf is not None
                return Handle(value, leaf)
            left, right = _children(handle)
            if index < left.core.geometry.hi:
                left = update(left)
            else:
                right = update(right)
            return _join(g, left, right, stats)

        return Version(self.arena, update(self.root))

    def weight(self, index: int, *, stats: Optional[Counters] = None) -> Fraction:
        if not isinstance(index, int) or not 0 <= index < self.arena.n:
            raise IndexError("coordinate index out of range")
        stats = stats if stats is not None else Counters()
        handle = self.root
        while True:
            stats.query_visits += 1
            g = handle.core.geometry
            if g.hi - g.lo == 1:
                return handle.mass
            left, right = _children(handle)
            handle = left if index < left.core.geometry.hi else right

    def prefix_moments(self, end: int, *,
                       stats: Optional[Counters] = None) -> tuple[Fraction, Fraction]:
        """Return total weight and coordinate first moment on [0,end)."""
        self._range_check(0, end)
        stats = stats if stats is not None else Counters()

        def query(handle: Handle) -> tuple[Fraction, Fraction]:
            stats.query_visits += 1
            g = handle.core.geometry
            if end <= g.lo:
                return ZERO, ZERO
            if g.hi <= end:
                return handle.mass, handle.first
            left, right = _children(handle)
            ml, xl = query(left)
            mr, xr = query(right)
            return ml + mr, xl + xr

        return query(self.root)

    def range_mass(self, lo: int, hi: int) -> Fraction:
        self._range_check(lo, hi)
        return self.prefix_moments(hi)[0] - self.prefix_moments(lo)[0]

    def materialize(self) -> tuple[Fraction, ...]:
        values: list[Fraction] = []

        def visit(handle: Handle) -> None:
            if handle.core.geometry.hi - handle.core.geometry.lo == 1:
                values.append(handle.mass)
                return
            left, right = _children(handle)
            visit(left)
            visit(right)

        visit(self.root)
        return tuple(values)

    def _range_check(self, lo: int, hi: int) -> None:
        if (not isinstance(lo, int) or not isinstance(hi, int)
                or not 0 <= lo <= hi <= self.arena.n):
            raise IndexError("expected 0 <= lo <= hi <= n")


@dataclass(frozen=True, slots=True)
class Witness:
    coordinate: Fraction
    side: str = "right"


@dataclass(frozen=True, slots=True)
class SignBlock:
    left: Fraction
    right: Fraction
    sign: int
    potential_left: Fraction
    potential_right: Fraction


@dataclass(frozen=True, slots=True)
class PairIndex:
    p: Version
    q: Version
    w1: Fraction
    ks: Fraction
    cramer_squared: Fraction
    min_cdf_gap: Fraction
    max_cdf_gap: Fraction
    min_cdf_witness: Witness
    max_cdf_witness: Witness
    min_integrated_gap: Fraction
    max_integrated_gap: Fraction
    min_integrated_witness: Witness
    max_integrated_witness: Witness
    total_integrated_gap: Fraction
    blocks: tuple[SignBlock, ...]
    block_starts: tuple[Fraction, ...]
    counters: dict[str, int] = field(compare=False)

    @property
    def p_le_st_q(self) -> bool:
        """First stochastic order: P is stochastically no larger than Q."""
        return self.min_cdf_gap >= 0

    @property
    def q_le_st_p(self) -> bool:
        return self.max_cdf_gap <= 0

    @property
    def p_le_cx_q(self) -> bool:
        """Convex order: E f(P) <= E f(Q) for every convex f."""
        return self.total_integrated_gap == 0 and self.max_integrated_gap <= 0

    @property
    def q_le_cx_p(self) -> bool:
        return self.total_integrated_gap == 0 and self.min_integrated_gap >= 0

    @property
    def p_le_icx_q(self) -> bool:
        """Increasing convex order, from all stop-loss inequalities."""
        return self.max_integrated_gap <= self.total_integrated_gap

    @property
    def q_le_icx_p(self) -> bool:
        return self.min_integrated_gap >= self.total_integrated_gap

    def cdf_gap(self, coordinate: Rational) -> Fraction:
        x = _q(coordinate)
        end = bisect_right(self.p.arena.coordinates, x)
        a = self.p.prefix_moments(end)[0] / self.p.total
        b = self.q.prefix_moments(end)[0] / self.q.total
        return a - b

    def edge_flow(self, index: int) -> Fraction:
        if not isinstance(index, int) or not 0 <= index < self.p.arena.n - 1:
            raise IndexError("edge index out of range")
        a = self.p.prefix_moments(index + 1)[0] / self.p.total
        b = self.q.prefix_moments(index + 1)[0] / self.q.total
        return a - b

    def integrated_gap(self, coordinate: Rational) -> Fraction:
        """Integral of F_P-F_Q from -infinity to coordinate."""
        x = _q(coordinate)
        end = bisect_right(self.p.arena.coordinates, x)
        pm, px = self.p.prefix_moments(end)
        qm, qx = self.q.prefix_moments(end)
        return (x * pm - px) / self.p.total - (x * qm - qx) / self.q.total

    def stop_loss_gap(self, coordinate: Rational) -> Fraction:
        """E_P[(X-t)_+] - E_Q[(X-t)_+] at t=coordinate."""
        return self.integrated_gap(coordinate) - self.total_integrated_gap

    def potential(self, coordinate: Rational) -> Fraction:
        """An optimal 1-Lipschitz W1 dual potential, constant off support."""
        x = _q(coordinate)
        if not self.blocks or x <= self.blocks[0].left:
            return ZERO
        if x >= self.blocks[-1].right:
            return self.blocks[-1].potential_right
        j = bisect_right(self.block_starts, x) - 1
        block = self.blocks[j]
        return block.potential_left - block.sign * (x - block.left)

    def potential_expectation(self, version: Version, *,
                              stats: Optional[Counters] = None) -> Fraction:
        """Evaluate E_version[phi] by one traversal of potential boundaries.

        A subtree whose support coordinates lie in one affine piece is
        summarized using just its mass and coordinate first moment.  A
        left-to-right piece cursor avoids a binary search at every visited
        subtree.  Work is O(1+S log(1+n/S)) for S retained pieces.
        """
        if version.arena is not self.p.arena:
            raise ValueError("version must use the index's coordinate Arena")
        if version.total <= 0:
            raise ValueError("a probability law must have positive total mass")
        if not self.blocks:
            return ZERO
        stats = stats if stats is not None else Counters()
        cursor = 0
        xs = version.arena.coordinates

        def visit(handle: Handle) -> Fraction:
            nonlocal cursor
            stats.query_visits += 1
            g = handle.core.geometry
            while (cursor + 1 < len(self.blocks)
                   and g.x_left >= self.blocks[cursor].right):
                cursor += 1
            block = self.blocks[cursor]
            if xs[g.hi - 1] <= block.right:
                intercept = block.potential_left + block.sign * block.left
                return intercept * handle.mass - block.sign * handle.first
            left, right = _children(handle)
            return visit(left) + visit(right)

        return visit(version.root) / version.total

    def potential_gap(self, v: Version, w: Version) -> Fraction:
        """The signed certified lower bound E_v[phi]-E_w[phi] on W1(v,w)."""
        return self.potential_expectation(v) - self.potential_expectation(w)

    def w1_lower_bound(self, v: Version, w: Version) -> Fraction:
        """A reusable exact lower bound, using both phi and -phi."""
        return abs(self.potential_gap(v, w))


def compare(p: Version, q: Version, *,
            stats: Optional[Counters] = None) -> PairIndex:
    """Construct exact CDF geometry and a compressed optimal dual potential.

    Aligned shared cores, or a zero mass on either side, certify monotonicity
    of the local CDF gap.  Same-sign endpoint bounds certify an entire spatial
    interval; otherwise refinement proceeds only where needed.  The incoming
    CDF imbalance is carried through zero-mass intervals.
    """
    if p.arena is not q.arena:
        raise ValueError("versions must share one coordinate Arena")
    if p.total <= 0 or q.total <= 0:
        raise ValueError("both versions must have positive total mass")
    stats = stats if stats is not None else Counters()
    wp, wq = p.total, q.total
    xs = p.arena.coordinates
    d = h = w1 = squared = ZERO
    d_min = d_max = h_min = h_max = ZERO
    d_min_w = d_max_w = Witness(xs[0], "left")
    h_min_w = h_max_w = Witness(xs[0])
    blocks: list[SignBlock] = []
    phi = ZERO

    def accept(a: Handle, b: Handle, template: Core, gamma: Fraction,
               d_out: Fraction, sign: int) -> None:
        nonlocal d, h, w1, squared, d_min, d_max, h_min, h_max
        nonlocal d_min_w, d_max_w, h_min_w, h_max_w, phi
        g = a.core.geometry
        stats.certified_blocks += 1
        local_first = gamma * template.prefix_first
        area = d * g.length + local_first
        # The same law works for one-sided and both-zero blocks.
        squared += (d * d * g.length + 2 * d * local_first
                    + gamma * gamma * template.prefix_second)
        w1 += sign * area
        h += area
        d = d_out
        if d < d_min:
            d_min, d_min_w = d, Witness(xs[g.hi - 1])
        if d > d_max:
            d_max, d_max_w = d, Witness(xs[g.hi - 1])
        if h < h_min:
            h_min, h_min_w = h, Witness(g.x_right)
        if h > h_max:
            h_max, h_max_w = h, Witness(g.x_right)
        if g.length > 0:
            phi_out = phi - sign * g.length
            if blocks and blocks[-1].sign == sign:
                old = blocks[-1]
                blocks[-1] = SignBlock(old.left, g.x_right, sign,
                                       old.potential_left, phi_out)
            else:
                blocks.append(SignBlock(g.x_left, g.x_right, sign, phi, phi_out))
            phi = phi_out

    def visit(a: Handle, b: Handle) -> None:
        stats.compare_visits += 1
        g = a.core.geometry
        ma, mb = a.mass, b.mass
        d_out = d + ma / wp - mb / wq
        template: Optional[Core] = None
        gamma = ZERO
        if a.core is b.core:
            template, gamma = a.core, a.scale / wp - b.scale / wq
        elif ma == 0:
            template, gamma = b.core, -b.scale / wq
        elif mb == 0:
            template, gamma = a.core, a.scale / wp
        if template is not None:
            if d >= 0 and d_out >= 0:
                accept(a, b, template, gamma, d_out, 1)
                return
            if d <= 0 and d_out <= 0:
                accept(a, b, template, gamma, d_out, -1)
                return
            if g.hi - g.lo == 1:
                accept(a, b, template, gamma, d_out, 1 if d_out >= 0 else -1)
                return
            stats.crossing_expansions += 1
        else:
            stats.mismatched_expansions += 1
        stats.expanded += 1
        al, ar = _children(a)
        bl, br = _children(b)
        visit(al, bl)
        visit(ar, br)

    visit(p.root, q.root)
    assert d == 0
    assert h == q.mean - p.mean
    assert w1 >= 0 and squared >= 0
    stats.retained_blocks = len(blocks)
    return PairIndex(
        p, q, w1, max(-d_min, d_max), squared, d_min, d_max,
        d_min_w, d_max_w, h_min, h_max, h_min_w, h_max_w, h,
        tuple(blocks), tuple(b.left for b in blocks), asdict(stats),
    )
