"""Persistent rank-transport reservoirs over a canonical dyadic bitset.

The universe is ``range(2**height)``. Supports and samples are immutable integer
root handles owned by one :class:`Arena`. A root's meaning depends only on its
bits, not its edit history: the arena interns exact child tuples, resolving
dictionary hash collisions by ordinary tuple equality. No probabilistic
fingerprint is used as an equality certificate.

``refresh`` transports a *uniform* k-subset of one support to a uniform
k-subset of another, preserving as many entries as possible in expectation.
All roots remain usable. Equal-size transitions use no fresh randomness.
Shrinking transitions use exact uniform-integer draws only for vacant slots.
Growth uses an explicitly charged hypergeometric backend; the default is an
exact, intentionally simple integer-CDF implementation, not a constant-time
hypergeometric oracle.

Model and obligations
---------------------
* The input sample must be a subset of the old support and have size at most
  the new support. ``validate=True`` checks the subset condition by a separate
  scan whose work is deliberately excluded from the structural counters.
* For the distributional theorem, the input sample is uniform conditional on
  the pair of supports. An oblivious support sequence is sufficient. Support
  changes chosen after observing the sample need separate justification.
* ``rng.randrange(n)`` is modeled as an exact independent uniform integer in
  ``range(n)``. The default SystemRandom and seeded random.Random instances
  implement Python's usual random-integer interface. The only RNG operation
  used by this module is ``randrange(stop)``.
* Counts, coordinates, and handles fit the chosen word model. Python uses
  arbitrary-precision integers; the separately measured hypergeometric
  backend also uses potentially much larger binomial coefficients.
* An arena retains every interned node. History space, garbage collection,
  locking, and cross-arena interning are not hidden in the update bounds.

The representation is a research reference implementation, not a Durable7
port. Run the accompanying test and experiment scripts for validation.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from math import comb
from random import SystemRandom
from typing import Callable, Iterable, Iterator, Protocol


class RandomLike(Protocol):
    """Minimal injectable source of independent uniform integer draws."""

    def randrange(self, stop: int) -> int:
        ...


@dataclass
class Stats:
    """Operation counters; these are not elapsed-time measurements.

    ``rng_draws`` counts calls to randrange, not its internal rejection trials.
    ``rng_requested_bits`` sums ceil(log2(stop)), the width of the requested
    integer range, not the actual number of random bits consumed. The analogous
    ``hg_*`` counters identify the hypergeometric part of those requests.
    ``hg_integer_ops`` counts explicit large-integer multiply/divide/subtract
    operations in the reference backend; math.comb calls are counted separately.
    Their bit cost is deliberately not treated as constant.
    """

    pair_visits: int = 0
    intersection_visits: int = 0
    rank_visits: int = 0
    select_visits: int = 0
    assign_visits: int = 0
    complement_visits: int = 0
    enumerate_visits: int = 0
    dict_probes: int = 0
    allocations: int = 0
    aux_set_probes: int = 0
    rng_draws: int = 0
    rng_requested_bits: int = 0
    hg_terms: int = 0
    hg_integer_ops: int = 0
    hg_binomial_calls: int = 0
    hg_peak_integer_bits: int = 0
    hg_draws: int = 0
    hg_requested_bits: int = 0

    @property
    def structural_visits(self) -> int:
        return (
            self.pair_visits
            + self.intersection_visits
            + self.rank_visits
            + self.select_visits
            + self.assign_visits
            + self.complement_visits
            + self.enumerate_visits
        )


@dataclass(frozen=True, slots=True)
class _Node:
    height: int
    left: int
    right: int
    count: int


@dataclass(frozen=True, slots=True)
class Difference:
    """Reusable canonical masks for one ordered pair of supports."""

    source_root: int
    target_root: int
    removed_root: int
    added_root: int
    removed_count: int
    added_count: int
    arena_token: object = field(repr=False, compare=False)


@dataclass(frozen=True, slots=True)
class RefreshResult:
    """Successor sample and the exact sorted membership changes."""

    root: int
    removed: tuple[int, ...]
    added: tuple[int, ...]
    stats: Stats

    @property
    def replacements(self) -> int:
        return len(self.removed)


class Arena:
    """Exact canonical persistent bitsets over one fixed dyadic universe.

    Handles 0 and 1 denote the all-zero and all-one bitsets at every height.
    Other handles denote exact interned ``(height, left, right)`` tuples.
    Public methods interpret a root at this arena's full height. Nodes are
    immutable; only the arena's memo table grows.
    """

    empty = 0
    full = 1

    def __init__(self, height: int):
        if not isinstance(height, int) or isinstance(height, bool) or height < 0:
            raise ValueError("height must be a nonnegative integer")
        self.height = height
        self.universe_size = 1 << height
        self._nodes: list[_Node | None] = [None, None]
        self._unique: dict[tuple[int, int, int], int] = {}
        self._token = object()

    @property
    def node_count(self) -> int:
        """Number of mixed nodes ever interned in this arena."""
        return len(self._nodes) - 2

    def _check_root(self, root: int) -> None:
        if not isinstance(root, int) or not 0 <= root < len(self._nodes):
            raise ValueError("root is not a handle in this arena")
        if root > 1:
            node = self._nodes[root]
            if node is None or node.height != self.height:
                raise ValueError("root has the wrong height")

    def _check_key(self, key: int, *, endpoint: bool = False) -> None:
        upper = self.universe_size if endpoint else self.universe_size - 1
        if not isinstance(key, int) or not 0 <= key <= upper:
            raise ValueError("key is outside the universe")

    def _count(self, root: int, height: int) -> int:
        if root == 0:
            return 0
        if root == 1:
            return 1 << height
        node = self._nodes[root]
        assert node is not None
        return node.count

    def _children(self, root: int) -> tuple[int, int]:
        if root <= 1:
            return root, root
        node = self._nodes[root]
        assert node is not None
        return node.left, node.right

    def _intern(self, height: int, left: int, right: int, stats: Stats) -> int:
        if left == right and left <= 1:
            return left
        assert height > 0
        key = (height, left, right)
        stats.dict_probes += 1
        found = self._unique.get(key)
        if found is not None:
            return found
        root = len(self._nodes)
        count = self._count(left, height - 1) + self._count(right, height - 1)
        self._nodes.append(_Node(height, left, right, count))
        self._unique[key] = root
        stats.allocations += 1
        return root

    def count(self, root: int) -> int:
        self._check_root(root)
        return self._count(root, self.height)

    def assign(
        self,
        root: int,
        lo: int,
        hi: int,
        present: bool = True,
        stats: Stats | None = None,
    ) -> int:
        """Return a root with every key in the half-open interval assigned.

        The operation performs O(1+height) structural work independently of
        interval length. Equal resulting bitsets receive equal root handles.
        """
        self._check_root(root)
        self._check_key(lo, endpoint=True)
        self._check_key(hi, endpoint=True)
        if lo > hi:
            raise ValueError("range endpoints are inverted")
        if lo == hi:
            return root
        work = stats if stats is not None else Stats()
        value = int(bool(present))

        def visit(node: int, height: int, start: int) -> int:
            work.assign_visits += 1
            if node == value:
                return node
            end = start + (1 << height)
            if lo <= start and end <= hi:
                return value
            assert height > 0
            middle = start + (1 << (height - 1))
            left, right = self._children(node)
            if lo < middle:
                left = visit(left, height - 1, start)
            if hi > middle:
                right = visit(right, height - 1, middle)
            return self._intern(height, left, right, work)

        return visit(root, self.height, 0)

    def set(
        self, root: int, key: int, present: bool = True, stats: Stats | None = None
    ) -> int:
        """Persistent singleton insertion or deletion."""
        self._check_key(key)
        return self.assign(root, key, key + 1, present, stats)

    def from_items(self, values: Iterable[int], stats: Stats | None = None) -> int:
        root = self.empty
        work = stats if stats is not None else Stats()
        for value in values:
            root = self.set(root, value, True, work)
        return root

    def from_ranges(
        self, intervals: Iterable[tuple[int, int]], stats: Stats | None = None
    ) -> int:
        root = self.empty
        work = stats if stats is not None else Stats()
        for lo, hi in intervals:
            root = self.assign(root, lo, hi, True, work)
        return root

    def contains(self, root: int, key: int, stats: Stats | None = None) -> bool:
        self._check_root(root)
        self._check_key(key)
        work = stats if stats is not None else Stats()
        height = self.height
        while True:
            work.rank_visits += 1
            if root <= 1:
                return bool(root)
            height -= 1
            left, right = self._children(root)
            root = right if key & (1 << height) else left

    def rank(self, root: int, key: int, stats: Stats | None = None) -> int:
        """Count selected keys strictly below key; key may equal universe_size."""
        self._check_root(root)
        self._check_key(key, endpoint=True)
        work = stats if stats is not None else Stats()
        height = self.height
        result = 0
        while True:
            work.rank_visits += 1
            if root == 0 or key == 0:
                return result
            if root == 1:
                return result + key
            if key == (1 << height):
                return result + self._count(root, height)
            height -= 1
            middle = 1 << height
            left, right = self._children(root)
            if key <= middle:
                root = left
            else:
                result += self._count(left, height)
                key -= middle
                root = right

    def select(self, root: int, rank: int, stats: Stats | None = None) -> int:
        """Return the zero-based rank-th selected key."""
        self._check_root(root)
        if not isinstance(rank, int) or not 0 <= rank < self.count(root):
            raise ValueError("rank is outside the bitset")
        work = stats if stats is not None else Stats()
        return self._select(root, self.height, 0, rank, work)

    def _select(self, root: int, height: int, start: int, rank: int, stats: Stats) -> int:
        while True:
            stats.select_visits += 1
            if root == 1:
                return start + rank
            assert root > 1 and height > 0
            height -= 1
            left, right = self._children(root)
            left_count = self._count(left, height)
            if rank < left_count:
                root = left
            else:
                rank -= left_count
                start += 1 << height
                root = right

    def _items(
        self, root: int, height: int, start: int, stats: Stats
    ) -> Iterator[int]:
        stats.enumerate_visits += 1
        if root == 0:
            return
        if root == 1:
            yield from range(start, start + (1 << height))
            return
        left, right = self._children(root)
        yield from self._items(left, height - 1, start, stats)
        yield from self._items(right, height - 1, start + (1 << (height - 1)), stats)

    def items(self, root: int, stats: Stats | None = None) -> Iterator[int]:
        """Enumerate selected keys in increasing order; full runs expand lazily."""
        self._check_root(root)
        work = stats if stats is not None else Stats()
        return self._items(root, self.height, 0, work)

    def to_list(self, root: int) -> list[int]:
        return list(self.items(root))

    def compile_difference(
        self, source: int, target: int, stats: Stats | None = None
    ) -> Difference:
        """Compile source-minus-target and target-minus-source together.

        ``pair_visits`` is the exact number of aligned subtree pairs examined.
        Equal canonical handles terminate immediately. Opposite uniform nodes
        terminate with uniform masks. Every other pair is recursively refined.
        No claim is made that this frontier equals edit count or Hamming distance.
        """
        self._check_root(source)
        self._check_root(target)
        work = stats if stats is not None else Stats()

        def visit(a: int, b: int, height: int) -> tuple[int, int]:
            work.pair_visits += 1
            if a == b:
                return 0, 0
            if a == 1 and b == 0:
                return 1, 0
            if a == 0 and b == 1:
                return 0, 1
            assert height > 0
            a_left, a_right = self._children(a)
            b_left, b_right = self._children(b)
            x_left, y_left = visit(a_left, b_left, height - 1)
            x_right, y_right = visit(a_right, b_right, height - 1)
            return (
                self._intern(height, x_left, x_right, work),
                self._intern(height, y_left, y_right, work),
            )

        removed, added = visit(source, target, self.height)
        return Difference(
            source,
            target,
            removed,
            added,
            self.count(removed),
            self.count(added),
            self._token,
        )

    def intersection_report(
        self, sample: int, mask: int, stats: Stats | None = None
    ) -> list[int]:
        """Report sampled keys in a mask, pruning empty or fully covered pieces."""
        self._check_root(sample)
        self._check_root(mask)
        work = stats if stats is not None else Stats()
        result: list[int] = []

        def visit(s: int, m: int, height: int, start: int) -> None:
            work.intersection_visits += 1
            if s == 0 or m == 0:
                return
            if m == 1:
                result.extend(self._items(s, height, start, work))
                return
            assert height > 0
            s_left, s_right = self._children(s)
            m_left, m_right = self._children(m)
            visit(s_left, m_left, height - 1, start)
            visit(s_right, m_right, height - 1, start + (1 << (height - 1)))

        visit(sample, mask, self.height, 0)
        return result

    def complement_select(
        self,
        support: int,
        sample: int,
        rank: int,
        stats: Stats | None = None,
    ) -> int:
        """Select from support-minus-sample, assuming sample is a subset.

        Cached count differences drive one descent; no complement root is built.
        The subset precondition is not scanned on this timed path.
        """
        self._check_root(support)
        self._check_root(sample)
        available = self.count(support) - self.count(sample)
        if not isinstance(rank, int) or not 0 <= rank < available:
            raise ValueError("rank is outside support-minus-sample")
        work = stats if stats is not None else Stats()
        height = self.height
        start = 0
        while True:
            work.complement_visits += 1
            if sample == 0:
                return self._select(support, height, start, rank, work)
            assert height > 0
            height -= 1
            b_left, b_right = self._children(support)
            s_left, s_right = self._children(sample)
            left_count = self._count(b_left, height) - self._count(s_left, height)
            if left_count < 0:
                raise ValueError("sample is not a subset of support")
            if rank < left_count:
                support, sample = b_left, s_left
            else:
                rank -= left_count
                start += 1 << height
                support, sample = b_right, s_right


def _draw(rng: RandomLike | None, stop: int, stats: Stats, *, hg: bool = False) -> int:
    if stop <= 0:
        raise ValueError("cannot draw from an empty integer range")
    # A singleton choice is deterministic and requires no random operation.
    if stop == 1:
        return 0
    if rng is None:
        rng = SystemRandom()
    width = (stop - 1).bit_length()
    stats.rng_draws += 1
    stats.rng_requested_bits += width
    if hg:
        stats.hg_draws += 1
        stats.hg_requested_bits += width
    value = rng.randrange(stop)
    if not isinstance(value, int) or not 0 <= value < stop:
        raise ValueError("rng.randrange returned a value outside its requested range")
    return value


def exact_hypergeometric(
    total: int, success: int, draws: int, rng: RandomLike | None, stats: Stats
) -> int:
    """Exact reference HG(total, success, draws) by integer CDF inversion.

    This is deliberately not a constant-time implementation. A draw can require
    Theta(draws) CDF terms and binomial coefficients with Theta(total) bits.
    Its full cost is the separate T_HG term in a growth refresh bound. Counters
    expose CDF terms, binomial calls, explicit large-integer operations, peak
    intermediate width, and requested random-integer width.
    """
    if not (0 <= success <= total and 0 <= draws <= total):
        raise ValueError("invalid hypergeometric parameters")
    failures = total - success
    lo = max(0, draws - failures)
    hi = min(draws, success)
    if lo == hi:
        return lo
    denominator = comb(total, draws)
    weight = comb(success, lo) * comb(failures, draws - lo)
    stats.hg_binomial_calls += 3
    stats.hg_integer_ops += 1
    stats.hg_peak_integer_bits = max(
        stats.hg_peak_integer_bits, denominator.bit_length(), weight.bit_length()
    )
    ticket = _draw(rng, denominator, stats, hg=True)
    for value in range(lo, hi + 1):
        stats.hg_terms += 1
        if ticket < weight:
            return value
        ticket -= weight
        stats.hg_integer_ops += 1
        if value < hi:
            numerator = weight * (success - value) * (draws - value)
            divisor = (value + 1) * (failures - draws + value + 1)
            weight, remainder = divmod(numerator, divisor)
            assert remainder == 0
            stats.hg_integer_ops += 4
            stats.hg_peak_integer_bits = max(
                stats.hg_peak_integer_bits, numerator.bit_length(), divisor.bit_length()
            )
    raise AssertionError("hypergeometric masses did not sum to their denominator")


HypergeometricSampler = Callable[[int, int, int, RandomLike | None, Stats], int]


def sample_uniform(
    arena: Arena,
    support: int,
    k: int,
    rng: RandomLike | None = None,
    stats: Stats | None = None,
) -> int:
    """Build an initial uniform k-subset in O(k(1+height)) structural work."""
    size = arena.count(support)
    if not isinstance(k, int) or not 0 <= k <= size:
        raise ValueError("sample size is outside the support cardinality")
    work = stats if stats is not None else Stats()
    root = arena.empty
    for selected in range(k):
        rank = _draw(rng, size - selected, work)
        key = arena.complement_select(support, root, rank, work)
        root = arena.set(root, key, True, work)
    return root


def refresh(
    arena: Arena,
    source: int,
    target: int,
    sample: int,
    rng: RandomLike | None = None,
    *,
    validate: bool = False,
    hypergeom_sampler: HypergeometricSampler | None = None,
    difference: Difference | None = None,
) -> RefreshResult:
    """Transport a fixed-size uniform sample across a support transition.

    Without a supplied bridge, compile_difference is included in the counters.
    A prepared Difference can be reused for many samples; source, target and
    arena identities are verified in O(1), and pair_visits then remains zero.

    Non-growing transition: pair rank q in source-minus-target with rank q in
    target-minus-source whenever that rank exists. Sampled unpaired deaths are
    holes, filled uniformly without replacement from target-minus-current.

    Growing transition: pad the source with b-a dummy elements, expand its
    sample using a hypergeometric count, and map the padded universe bijectively
    to target. Only evicted or mapped sample entries are visited individually.
    The default hypergeometric backend's cost is additional and explicitly
    measured; a caller may inject a different proven backend.
    """
    a = arena.count(source)
    b = arena.count(target)
    k = arena.count(sample)
    if k > min(a, b):
        raise ValueError("sample cardinality must not exceed either support")
    if validate and any(not arena.contains(source, key) for key in arena.items(sample)):
        raise ValueError("sample is not a subset of the source support")
    work = Stats()
    if difference is None:
        difference = arena.compile_difference(source, target, work)
    elif (
        difference.arena_token is not arena._token
        or difference.source_root != source
        or difference.target_root != target
    ):
        raise ValueError("compiled difference belongs to another arena or support pair")
    x = difference.removed_root
    y = difference.added_root
    current = sample
    removed: list[int] = []
    added: list[int] = []

    if b <= a:
        deaths = arena.intersection_report(current, x, work)
        for key in deaths:
            current = arena.set(current, key, False, work)
        removed.extend(deaths)
        holes = 0
        for key in deaths:
            rank = arena.rank(x, key, work)
            if rank < difference.added_count:
                replacement = arena.select(y, rank, work)
                current = arena.set(current, replacement, True, work)
                added.append(replacement)
            else:
                holes += 1
        for _ in range(holes):
            vacant = b - arena.count(current)
            rank = _draw(rng, vacant, work)
            replacement = arena.complement_select(target, current, rank, work)
            current = arena.set(current, replacement, True, work)
            added.append(replacement)
    else:
        padding = b - a
        backend = hypergeom_sampler or exact_hypergeometric
        count = backend(b, padding, k, rng, work)
        lower = max(0, k - a)
        upper = min(k, padding)
        if not isinstance(count, int) or not lower <= count <= upper:
            raise ValueError("hypergeometric backend returned an impossible count")
        # Uniformly evict count distinct old entries without scanning the sample.
        for _ in range(count):
            rank = _draw(rng, arena.count(current), work)
            key = arena.select(current, rank, work)
            current = arena.set(current, key, False, work)
            removed.append(key)
        deaths = arena.intersection_report(current, x, work)
        for key in deaths:
            current = arena.set(current, key, False, work)
        removed.extend(deaths)
        for key in deaths:
            rank = arena.rank(x, key, work)
            replacement = arena.select(y, rank, work)
            current = arena.set(current, replacement, True, work)
            added.append(replacement)
        # Floyd's algorithm samples count distinct dummy ranks in O(count)
        # expected dictionary work. These are the last padding ranks of y.
        chosen: set[int] = set()
        for last in range(padding - count, padding):
            candidate = _draw(rng, last + 1, work)
            work.aux_set_probes += 1
            dummy = last if candidate in chosen else candidate
            chosen.add(dummy)
            replacement = arena.select(y, difference.removed_count + dummy, work)
            current = arena.set(current, replacement, True, work)
            added.append(replacement)

    assert arena.count(current) == k
    assert len(removed) == len(added)
    return RefreshResult(current, tuple(sorted(removed)), tuple(sorted(added)), work)
