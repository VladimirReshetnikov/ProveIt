"""RatioBridge: exact comparisons and couplings of persistent weighted arrays.

This is a reference implementation over nonnegative fractions.  An immutable
dyadic tree separates a node's structural core from its scalar multiplier, so
scaling an entire subtree preserves the identity of its core.  Comparisons can
then recognize proportional subtrees without reading their individual leaves.

Arithmetic-operation bounds treat Fraction operations and exact Bernoulli
choices as primitives.  Python's integer arithmetic and ``randrange`` also pay
for operand bit lengths; no constant-bit or wall-clock claim is made here.
Every randomized decision goes through the public ``bernoulli`` function.

All coordinate intervals are zero-based and half-open.  Run masses and run
prefixes are probabilities normalized separately in the two source versions.
``sample_mass_interval`` instead takes coordinates in the version's RAW mass.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import random
from typing import Iterable, Optional


ZERO = Fraction(0)
ONE = Fraction(1)


def _fraction(value) -> Fraction:
    """Accept exact rational inputs; silently rounded probabilities are forbidden."""
    if isinstance(value, (int, Fraction)):
        return Fraction(value)
    raise TypeError("Use an int or fractions.Fraction, not floating point")


@dataclass
class Stats:
    """Optional structural counters; pass a fresh instance for a fresh operation."""

    core_allocations: int = 0
    ref_allocations: int = 0
    update_visits: int = 0
    compare_visits: int = 0
    frontier_blocks: int = 0
    sample_steps: int = 0
    coin_calls: int = 0
    run_search_steps: int = 0
    spectrum_steps: int = 0
    query_visits: int = 0


def bernoulli(prob: Fraction, rng=None, stats: Optional[Stats] = None) -> bool:
    """An exact Bernoulli choice for a rational probability.

    ``randrange`` uses integer rejection internally.  Thus the tree algorithms
    have bounded depth and no *distribution-level* rejection loop; random-bit
    generation itself is not claimed to have bounded worst-case bit cost.
    This function may be replaced in tests by a symbolic branching oracle.
    """
    prob = _fraction(prob)
    if not ZERO <= prob <= ONE:
        raise ValueError("A Bernoulli probability must lie in [0,1]")
    if prob == ZERO:
        return False
    if prob == ONE:
        return True
    if stats is not None:
        stats.coin_calls += 1
    generator = random if rng is None else rng
    return generator.randrange(prob.denominator) < prob.numerator


@dataclass(frozen=True, slots=True, eq=False)
class Core:
    """An immutable structural node, excluding its incoming scalar."""

    left: Optional["Ref"]
    right: Optional["Ref"]
    total: Fraction

    @property
    def is_leaf(self) -> bool:
        return self.left is None


@dataclass(frozen=True, slots=True, eq=False)
class Ref:
    core: Core
    scale: Fraction

    @property
    def total(self) -> Fraction:
        return self.scale * self.core.total


# All leaves have the same core.  Their incoming scalar is their actual weight.
LEAF_CORE = Core(None, None, ONE)


def _ref(core: Core, scale: Fraction, stats: Optional[Stats]) -> Ref:
    if stats is not None:
        stats.ref_allocations += 1
    return Ref(core, scale)


def _scaled(ref: Ref, factor: Fraction, stats: Optional[Stats]) -> Ref:
    if factor == ONE or ref.total == ZERO:
        return ref
    return _ref(ref.core, ref.scale * factor, stats)


def _node(left: Ref, right: Ref, stats: Optional[Stats]) -> Ref:
    if stats is not None:
        stats.core_allocations += 1
    return _ref(Core(left, right, left.total + right.total), ONE, stats)


def _effective_children(ref: Ref, stats: Optional[Stats]):
    core = ref.core
    assert core.left is not None and core.right is not None
    return (_scaled(core.left, ref.scale, stats),
            _scaled(core.right, ref.scale, stats))


def _set(ref: Ref, lo: int, hi: int, index: int, value: Fraction,
         stats: Optional[Stats]) -> Ref:
    if stats is not None:
        stats.update_visits += 1
    if hi - lo == 1:
        if ref.total == value:
            return ref
        return _ref(LEAF_CORE, value, stats)
    left, right = _effective_children(ref, stats)
    mid = (lo + hi) // 2
    if index < mid:
        new_left = _set(left, lo, mid, index, value, stats)
        if new_left is left:
            return ref
        return _node(new_left, right, stats)
    new_right = _set(right, mid, hi, index, value, stats)
    if new_right is right:
        return ref
    return _node(left, new_right, stats)


def _scale_range(ref: Ref, lo: int, hi: int, start: int, stop: int,
                 factor: Fraction, stats: Optional[Stats]) -> Ref:
    if stats is not None:
        stats.update_visits += 1
    if stop <= lo or hi <= start or ref.total == ZERO:
        return ref
    if start <= lo and hi <= stop:
        return _scaled(ref, factor, stats)
    left, right = _effective_children(ref, stats)
    mid = (lo + hi) // 2
    new_left = _scale_range(left, lo, mid, start, stop, factor, stats)
    new_right = _scale_range(right, mid, hi, start, stop, factor, stats)
    if new_left is left and new_right is right:
        return ref
    return _node(new_left, new_right, stats)


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    """An immutable array version over a fixed finite key universe."""

    root: Ref
    n: int
    capacity: int
    arena: object

    @property
    def total(self) -> Fraction:
        return self.root.total

    def _index(self, index: int) -> None:
        if not isinstance(index, int) or not 0 <= index < self.n:
            raise IndexError("Index outside the fixed universe")

    def _interval(self, lo: int, hi: int) -> None:
        if (not isinstance(lo, int) or not isinstance(hi, int)
                or not 0 <= lo <= hi <= self.n):
            raise ValueError("Expected 0 <= lo <= hi <= n")

    def set(self, index: int, value, stats: Optional[Stats] = None) -> "Version":
        self._index(index)
        value = _fraction(value)
        if value < ZERO:
            raise ValueError("Weights must be nonnegative")
        root = _set(self.root, 0, self.capacity, index, value, stats)
        if root is self.root:
            return self
        return Version(root, self.n, self.capacity, self.arena)

    def scale(self, lo: int, hi: int, factor,
              stats: Optional[Stats] = None) -> "Version":
        self._interval(lo, hi)
        factor = _fraction(factor)
        if factor < ZERO:
            raise ValueError("Scale factors must be nonnegative")
        if factor == ONE or lo == hi or self.total == ZERO:
            return self
        # The padded coordinates are zero, so this can scale the entire root.
        if lo == 0 and hi == self.n:
            if stats is not None:
                stats.update_visits += 1
            root = _scaled(self.root, factor, stats)
        else:
            root = _scale_range(self.root, 0, self.capacity, lo, hi, factor, stats)
        if root is self.root:
            return self
        return Version(root, self.n, self.capacity, self.arena)

    def weight(self, index: int, stats: Optional[Stats] = None) -> Fraction:
        self._index(index)
        core = self.root.core
        factor = self.root.scale
        lo, hi = 0, self.capacity
        while True:
            if stats is not None:
                stats.query_visits += 1
            if core.is_leaf:
                return factor * core.total
            mid = (lo + hi) // 2
            if index < mid:
                child = core.left
                hi = mid
            else:
                child = core.right
                lo = mid
            assert child is not None
            factor *= child.scale
            core = child.core

    def range_mass(self, lo: int, hi: int,
                   stats: Optional[Stats] = None) -> Fraction:
        self._interval(lo, hi)
        if lo == hi:
            return ZERO

        def visit(core: Core, scale: Fraction, left: int, right: int) -> Fraction:
            if stats is not None:
                stats.query_visits += 1
            if right <= lo or hi <= left or scale == ZERO or core.total == ZERO:
                return ZERO
            if lo <= left and right <= hi:
                return scale * core.total
            assert core.left is not None and core.right is not None
            mid = (left + right) // 2
            return (visit(core.left.core, scale * core.left.scale, left, mid)
                    + visit(core.right.core, scale * core.right.scale, mid, right))

        return visit(self.root.core, self.root.scale, 0, self.capacity)

    def prefix_mass(self, stop: int, stats: Optional[Stats] = None) -> Fraction:
        return self.range_mass(0, stop, stats)

    def sample_mass_interval(self, a, b, rng=None,
                             stats: Optional[Stats] = None) -> int:
        """Sample from raw CDF mass in [a,b), using one exact tree descent.

        A leaf's probability is the length of its mass interval intersected
        with [a,b), divided by b-a.  In the main use, a and b are exact CDF
        values at coordinate boundaries, so all selected leaf weights are
        included in full.  No common denominator for all leaves is needed.
        """
        a, b = _fraction(a), _fraction(b)
        if not ZERO <= a < b <= self.total:
            raise ValueError("Expected a nonempty raw mass interval within total")
        core, scale = self.root.core, self.root.scale
        lo, hi = 0, self.capacity
        while True:
            if stats is not None:
                stats.sample_steps += 1
            if core.is_leaf:
                assert lo < self.n and scale * core.total > ZERO
                return lo
            assert core.left is not None and core.right is not None
            mid = (lo + hi) // 2
            left_scale = scale * core.left.scale
            left_mass = left_scale * core.left.core.total
            if b <= left_mass:
                core, scale, hi = core.left.core, left_scale, mid
            elif a >= left_mass:
                a, b = a - left_mass, b - left_mass
                scale *= core.right.scale
                core, lo = core.right.core, mid
            elif bernoulli((left_mass - a) / (b - a), rng, stats):
                b = left_mass
                core, scale, hi = core.left.core, left_scale, mid
            else:
                a, b = ZERO, b - left_mass
                scale *= core.right.scale
                core, lo = core.right.core, mid

    def sample(self, rng=None, stats: Optional[Stats] = None) -> int:
        if self.total == ZERO:
            raise ValueError("Cannot sample a zero-mass version")
        return self.sample_mass_interval(ZERO, self.total, rng, stats)

    def sample_range(self, lo: int, hi: int, rng=None,
                     stats: Optional[Stats] = None) -> int:
        self._interval(lo, hi)
        a = self.prefix_mass(lo, stats)
        b = a + self.range_mass(lo, hi, stats)
        return self.sample_mass_interval(a, b, rng, stats)

    def select_mass(self, target, stats: Optional[Stats] = None) -> int:
        """Return the leaf whose raw half-open CDF interval contains target."""
        target = _fraction(target)
        if not ZERO <= target < self.total:
            raise ValueError("Expected 0 <= target < total")
        core, scale = self.root.core, self.root.scale
        lo, hi = 0, self.capacity
        while not core.is_leaf:
            if stats is not None:
                stats.query_visits += 1
            assert core.left is not None and core.right is not None
            left_scale = scale * core.left.scale
            left_mass = left_scale * core.left.core.total
            mid = (lo + hi) // 2
            if target < left_mass:
                core, scale, hi = core.left.core, left_scale, mid
            else:
                target -= left_mass
                scale *= core.right.scale
                core, lo = core.right.core, mid
        if stats is not None:
            stats.query_visits += 1
        assert lo < self.n
        return lo

    def quantile(self, probability, stats: Optional[Stats] = None) -> int:
        probability = _fraction(probability)
        if not ZERO <= probability < ONE:
            raise ValueError("Expected 0 <= probability < 1")
        return self.select_mass(probability * self.total, stats)

    def to_list(self) -> list[Fraction]:
        result: list[Fraction] = []

        def visit(core: Core, scale: Fraction) -> None:
            if core.is_leaf:
                result.append(scale * core.total)
                return
            assert core.left is not None and core.right is not None
            visit(core.left.core, scale * core.left.scale)
            visit(core.right.core, scale * core.right.scale)

        visit(self.root.core, self.root.scale)
        return result[:self.n]


class WeightTree:
    """Build the initial version; all subsequent versions share its arena."""

    def __init__(self, weights: Iterable, stats: Optional[Stats] = None):
        data = [_fraction(value) for value in weights]
        if not data:
            raise ValueError("The fixed universe must be nonempty")
        if any(value < ZERO for value in data):
            raise ValueError("Weights must be nonnegative")
        n = len(data)
        capacity = 1 << (n - 1).bit_length()
        data.extend([ZERO] * (capacity - n))

        def build(lo: int, hi: int) -> Ref:
            if hi - lo == 1:
                return _ref(LEAF_CORE, data[lo], stats)
            mid = (lo + hi) // 2
            return _node(build(lo, mid), build(mid, hi), stats)

        self.initial = Version(build(0, capacity), n, capacity, object())


@dataclass(frozen=True, slots=True)
class Run:
    """A coordinate interval with a constant extended P/Q likelihood ratio.

    Both-zero coordinates inside the interval are allowed.  They carry no mass
    and do not affect any ratio statement or sampling operation.
    """

    lo: int
    hi: int
    p_mass: Fraction
    q_mass: Fraction
    p_prefix: Fraction
    q_prefix: Fraction

    @property
    def ratio(self) -> Optional[Fraction]:
        """None means positive infinity (positive P mass and zero Q mass)."""
        return None if self.q_mass == ZERO else self.p_mass / self.q_mass


def _prefix(values: Iterable[Fraction]) -> tuple[Fraction, ...]:
    result = [ZERO]
    for value in values:
        result.append(result[-1] + value)
    return tuple(result)


def _choose_prefix(prefix, rng=None, stats: Optional[Stats] = None,
                   lo: int = 0, hi: Optional[int] = None) -> int:
    """Choose a positive-mass entry by exact binary Bernoulli descent."""
    if hi is None:
        hi = len(prefix) - 1
    if lo >= hi or prefix[hi] <= prefix[lo]:
        raise ValueError("Cannot sample an empty measure")
    while hi - lo > 1:
        if stats is not None:
            stats.run_search_steps += 1
        mid = (lo + hi) // 2
        left = prefix[mid] - prefix[lo]
        total = prefix[hi] - prefix[lo]
        if bernoulli(left / total, rng, stats):
            hi = mid
        else:
            lo = mid
    return lo


class RatioBridge:
    """Compile proportional runs and exact common/residual mass samplers."""

    def __init__(self, p: Version, q: Version, stats: Optional[Stats] = None):
        if p.n != q.n or p.capacity != q.capacity:
            raise ValueError("Versions must have the same fixed coordinate universe")
        if p.total == ZERO or q.total == ZERO:
            raise ValueError("Both source versions must have positive total mass")
        self.p, self.q = p, q
        self.p_total, self.q_total = p.total, q.total
        # Mutable records are private construction scratch, then frozen below.
        merged: list[list] = []
        frontier_size = 0

        def emit(lo: int, hi: int, pm: Fraction, qm: Fraction) -> None:
            nonlocal frontier_size
            frontier_size += 1
            if stats is not None:
                stats.frontier_blocks += 1
            hi = min(hi, p.n)
            assert lo < hi and pm + qm > ZERO
            # Skipped both-zero gaps do not prevent merging equal ratios.
            if merged and merged[-1][2] * qm == pm * merged[-1][3]:
                merged[-1][1] = hi
                merged[-1][2] += pm
                merged[-1][3] += qm
            else:
                merged.append([lo, hi, pm, qm])

        def visit(pc: Core, ps: Fraction, qc: Core, qs: Fraction,
                  lo: int, hi: int) -> None:
            if stats is not None:
                stats.compare_visits += 1
            pm, qm = ps * pc.total, qs * qc.total
            if pm == ZERO and qm == ZERO:
                return
            if pc is qc or pm == ZERO or qm == ZERO or hi - lo == 1:
                emit(lo, hi, pm, qm)
                return
            assert pc.left is not None and pc.right is not None
            assert qc.left is not None and qc.right is not None
            mid = (lo + hi) // 2
            visit(pc.left.core, ps * pc.left.scale,
                  qc.left.core, qs * qc.left.scale, lo, mid)
            visit(pc.right.core, ps * pc.right.scale,
                  qc.right.core, qs * qc.right.scale, mid, hi)

        visit(p.root.core, p.root.scale / p.total,
              q.root.core, q.root.scale / q.total, 0, p.capacity)
        pp = qq = ZERO
        runs = []
        for lo, hi, pm, qm in merged:
            runs.append(Run(lo, hi, pm, qm, pp, qq))
            pp, qq = pp + pm, qq + qm
        assert pp == ONE and qq == ONE
        self.runs = tuple(runs)
        self.frontier_size = frontier_size
        self._starts = tuple(run.lo for run in self.runs)
        self._common = _prefix(min(run.p_mass, run.q_mass) for run in self.runs)
        self._p_residual = _prefix(max(ZERO, run.p_mass - run.q_mass)
                                   for run in self.runs)
        self._q_residual = _prefix(max(ZERO, run.q_mass - run.p_mass)
                                   for run in self.runs)
        self.overlap = self._common[-1]
        self.tv = ONE - self.overlap
        assert self._p_residual[-1] == self._q_residual[-1] == self.tv
        self.triangular = sum(((run.p_mass - run.q_mass) ** 2
                               / (run.p_mass + run.q_mass)
                               for run in self.runs), ZERO)

    @property
    def run_count(self) -> int:
        return len(self.runs)

    def _sample_run(self, index: int, from_p: bool, rng=None,
                    stats: Optional[Stats] = None) -> int:
        run = self.runs[index]
        if from_p:
            source, total = self.p, self.p_total
            before, mass = run.p_prefix, run.p_mass
        else:
            source, total = self.q, self.q_total
            before, mass = run.q_prefix, run.q_mass
        return source.sample_mass_interval(before * total,
                                           (before + mass) * total, rng, stats)

    def sample_common(self, rng=None, stats: Optional[Stats] = None) -> int:
        """Sample from min(P,Q)/overlap; fail when the overlap is zero."""
        index = _choose_prefix(self._common, rng, stats)
        return self._sample_run(index, True, rng, stats)

    def sample_p_residual(self, rng=None, stats: Optional[Stats] = None) -> int:
        """Sample from (P-Q)_+/TV; fail when TV is zero."""
        index = _choose_prefix(self._p_residual, rng, stats)
        return self._sample_run(index, True, rng, stats)

    def sample_q_residual(self, rng=None, stats: Optional[Stats] = None) -> int:
        """Sample from (Q-P)_+/TV; fail when TV is zero."""
        index = _choose_prefix(self._q_residual, rng, stats)
        return self._sample_run(index, False, rng, stats)

    def sample_pair(self, rng=None, stats: Optional[Stats] = None) -> tuple[int, int]:
        """An exact maximal coupling, with at most two leaf-sampling descents."""
        if bernoulli(self.overlap, rng, stats):
            index = _choose_prefix(self._common, rng, stats)
            x = self._sample_run(index, True, rng, stats)
            return x, x
        pi = _choose_prefix(self._p_residual, rng, stats)
        qi = _choose_prefix(self._q_residual, rng, stats)
        return (self._sample_run(pi, True, rng, stats),
                self._sample_run(qi, False, rng, stats))

    def _run_for(self, x: int, stats: Optional[Stats] = None) -> int:
        lo, hi = 0, len(self.runs)
        while lo < hi:
            if stats is not None:
                stats.run_search_steps += 1
            mid = (lo + hi) // 2
            if self._starts[mid] <= x:
                lo = mid + 1
            else:
                hi = mid
        index = lo - 1
        if index < 0 or x >= self.runs[index].hi:
            raise ValueError("The coordinate has zero mass in both sources")
        return index

    def recouple(self, x: int, rng=None, validate: bool = True,
                 stats: Optional[Stats] = None) -> int:
        """Transport an existing X~P into Y~Q with minimum change probability.

        The caller's X must have law P conditional on the fixed chosen pair
        and bridge.  Choosing the target after observing X can violate this
        precondition.  Validation checks only P(x)>0, not this distributional
        condition.  With validate=False the caller certifies the support
        condition as well.  This avoids an extra leaf read and has expected
        work O(log(r+1)+TV(P,Q)*log(n+1)) under the stated condition.
        """
        self.p._index(x)
        if validate and self.p.weight(x, stats) == ZERO:
            raise ValueError("The supplied source coordinate has zero P mass")
        index = self._run_for(x, stats)
        run = self.runs[index]
        if run.p_mass == ZERO:
            raise ValueError("The supplied source coordinate has zero P mass")
        keep = min(ONE, run.q_mass / run.p_mass)
        if bernoulli(keep, rng, stats):
            return x
        target = _choose_prefix(self._q_residual, rng, stats)
        return self._sample_run(target, False, rng, stats)

    def recouple_certified(self, x: int, rng=None,
                           stats: Optional[Stats] = None) -> int:
        """As recouple; the caller certifies its conditional-law/support contract."""
        return self.recouple(x, rng, validate=False, stats=stats)

    @staticmethod
    def _mixture_parameters(s, t) -> tuple[Fraction, Fraction]:
        s, t = _fraction(s), _fraction(t)
        if not ZERO <= s <= ONE or not ZERO <= t <= ONE:
            raise ValueError("Mixture parameters must lie in [0,1]")
        return s, t

    def mixture_tv(self, s, t) -> Fraction:
        """TV between P_s=(1-s)P+sQ and P_t, with O(1) arithmetic."""
        s, t = self._mixture_parameters(s, t)
        return abs(s - t) * self.tv

    def sample_mixture_pair(self, s, t, rng=None,
                            stats: Optional[Stats] = None) -> tuple[int, int]:
        """Maximally couple two mixtures without compiling another bridge.

        For s<=t their common measure is
        (1-t)P+sQ+(t-s)min(P,Q).  Their residual measures are (t-s) times
        the original P and Q residuals.  The symmetric case swaps outputs.
        """
        s, t = self._mixture_parameters(s, t)
        reverse = s > t
        low, high = (t, s) if reverse else (s, t)
        gap = high - low
        common = ONE - gap * self.tv
        if bernoulli(common, rng, stats):
            pieces = _prefix((ONE - high, low, gap * self.overlap))
            choice = _choose_prefix(pieces, rng, stats)
            if choice == 0:
                x = self.p.sample(rng, stats)
            elif choice == 1:
                x = self.q.sample(rng, stats)
            else:
                run = _choose_prefix(self._common, rng, stats)
                x = self._sample_run(run, True, rng, stats)
            return x, x
        pi = _choose_prefix(self._p_residual, rng, stats)
        qi = _choose_prefix(self._q_residual, rng, stats)
        pair = (self._sample_run(pi, True, rng, stats),
                self._sample_run(qi, False, rng, stats))
        return (pair[1], pair[0]) if reverse else pair

    def spectrum(self, stats: Optional[Stats] = None) -> "LikelihoodSpectrum":
        """Sort the r runs by ratio in O(r log(r+1)) additional operations."""
        return LikelihoodSpectrum(self, stats)


class LikelihoodSpectrum:
    """Sorted likelihood ratios for arbitrary thresholds and class priors.

    Duplicate ratios are retained, so every entry still directly identifies a
    spatial run and can be sampled without a secondary member index.
    """

    def __init__(self, bridge: RatioBridge, stats: Optional[Stats] = None):
        self.bridge = bridge

        def key(index: int):
            run = bridge.runs[index]
            return (run.q_mass == ZERO,
                    ZERO if run.q_mass == ZERO else run.p_mass / run.q_mass)

        self.order = tuple(sorted(range(len(bridge.runs)), key=key))
        finite = [bridge.runs[i].p_mass / bridge.runs[i].q_mass
                  for i in self.order if bridge.runs[i].q_mass != ZERO]
        self.ratios = tuple(finite) + (None,) * (len(self.order) - len(finite))
        self.finite_count = len(finite)
        self._p = _prefix(bridge.runs[i].p_mass for i in self.order)
        self._q = _prefix(bridge.runs[i].q_mass for i in self.order)
        if stats is not None:
            # Counts represented runs, not Python's internal sort comparisons.
            stats.spectrum_steps += len(self.order)

    def _threshold(self, t) -> Fraction:
        t = _fraction(t)
        if t < ZERO:
            raise ValueError("The likelihood threshold must be nonnegative")
        return t

    def _cut(self, t: Fraction, stats: Optional[Stats]) -> int:
        lo, hi = 0, self.finite_count
        while lo < hi:
            if stats is not None:
                stats.spectrum_steps += 1
            mid = (lo + hi) // 2
            ratio = self.ratios[mid]
            assert ratio is not None
            if ratio <= t:
                lo = mid + 1
            else:
                hi = mid
        return lo

    def hockey_stick(self, t, stats: Optional[Stats] = None) -> Fraction:
        """Return H(t)=sum_i max(P_i-t Q_i,0) in O(log(r+1))."""
        t = self._threshold(t)
        cut = self._cut(t, stats)
        return (ONE - self._p[cut]) - t * (ONE - self._q[cut])

    def overlap(self, t=ONE, stats: Optional[Stats] = None) -> Fraction:
        """Return sum_i min(P_i,t Q_i), with finite t>=0."""
        return ONE - self.hockey_stick(t, stats)

    def bayes_risk(self, prior, stats: Optional[Stats] = None) -> Fraction:
        """Exact minimum error sum min(prior*P,(1-prior)*Q)."""
        prior = _fraction(prior)
        if not ZERO <= prior <= ONE:
            raise ValueError("A class prior must lie in [0,1]")
        if prior == ZERO or prior == ONE:
            return ZERO
        return prior * self.overlap((ONE - prior) / prior, stats)

    def scaled_overlap(self, a, b, stats: Optional[Stats] = None) -> Fraction:
        """Return sum min(a*P_i,b*Q_i) for arbitrary nonnegative masses."""
        a, b = _fraction(a), _fraction(b)
        if a < ZERO or b < ZERO:
            raise ValueError("Mixture coefficients must be nonnegative")
        if a == ZERO or b == ZERO:
            return ZERO
        return a * self.overlap(b / a, stats)

    def tail_masses(self, t, stats: Optional[Stats] = None) -> tuple[Fraction, Fraction]:
        """Return P[P/Q>t] and Q[P/Q>t], including infinite ratios."""
        t = self._threshold(t)
        cut = self._cut(t, stats)
        return ONE - self._p[cut], ONE - self._q[cut]

    def sample_positive(self, t, rng=None, stats: Optional[Stats] = None) -> int:
        """Sample exactly from (P-tQ)_+ normalized to mass one.

        A zero positive-part mass raises ValueError.  Threshold-specific masses
        are evaluated from two prefix arrays during a binary descent; no new
        array or alias table is built for a new t.
        """
        t = self._threshold(t)
        lo, hi = self._cut(t, stats), len(self.order)

        def mass(left: int, right: int) -> Fraction:
            return ((self._p[right] - self._p[left])
                    - t * (self._q[right] - self._q[left]))

        if lo >= hi or mass(lo, hi) == ZERO:
            raise ValueError("The positive-part measure has zero mass")
        while hi - lo > 1:
            if stats is not None:
                stats.spectrum_steps += 1
            mid = (lo + hi) // 2
            if bernoulli(mass(lo, mid) / mass(lo, hi), rng, stats):
                hi = mid
            else:
                lo = mid
        return self.bridge._sample_run(self.order[lo], True, rng, stats)

    def sample_overlap(self, t=ONE, rng=None, stats: Optional[Stats] = None) -> int:
        """Sample from min(P,tQ), using the same sorted run index."""
        t = self._threshold(t)
        cut = self._cut(t, stats)
        lower = self._p[cut]
        upper = t * (ONE - self._q[cut])
        total = lower + upper
        if total == ZERO:
            raise ValueError("The overlap measure has zero mass")
        if bernoulli(lower / total, rng, stats):
            slot = _choose_prefix(self._p, rng, stats, 0, cut)
            return self.bridge._sample_run(self.order[slot], True, rng, stats)
        slot = _choose_prefix(self._q, rng, stats, cut, len(self.order))
        return self.bridge._sample_run(self.order[slot], False, rng, stats)


__all__ = ["Stats", "Core", "Ref", "Version", "WeightTree", "Run",
           "RatioBridge", "LikelihoodSpectrum", "bernoulli"]
