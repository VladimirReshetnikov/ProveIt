"""Exact persistent fixed-quota product-weight sampling.

The law of an s-element subset A is proportional to prod(weights[i] for i in A).
This is the fixed-size product-weight (conditional Bernoulli) law, not the
successive probability-proportional-to-size / exponential-race law.

All probability arithmetic is integer or fractions.Fraction arithmetic.
An existing sample can be resized under the SAME weight index.  Increasing
the quota only inserts identifiers; decreasing it only removes identifiers.
The caller is responsible for passing a sample with the source law.  In
particular, reweight(index, ...) does not refresh an old sample's law.

Python's arbitrary-precision arithmetic has nonconstant bit costs.  The
paper's arithmetic-operation bounds count scalar arithmetic separately.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm
from random import Random
from typing import Iterator, Sequence


Rational = int | Fraction


@dataclass(frozen=True, slots=True)
class SplitCDF:
    """Positive integer atom masses, stored as an inclusive cumulative sum.

    Entry t corresponds to left quota low+t.  A row's common integer scale
    is arbitrary: coupling only uses ratios, and each row may be reduced by
    its own greatest common divisor.
    """

    low: int
    cumulative: tuple[int, ...]

    @property
    def high(self) -> int:
        return self.low + len(self.cumulative) - 1

    @property
    def total(self) -> int:
        return self.cumulative[-1]

    def atom(self, left_quota: int) -> tuple[int, int]:
        """Return (mass strictly before the atom, mass of the atom)."""
        offset = left_quota - self.low
        if not 0 <= offset < len(self.cumulative):
            raise ValueError("left quota is outside the source support")
        before = self.cumulative[offset - 1] if offset else 0
        return before, self.cumulative[offset] - before


@dataclass(frozen=True, slots=True)
class IndexNode:
    start: int
    stop: int
    left: IndexNode | None
    right: IndexNode | None
    elementary: tuple[Fraction, ...]
    splits: tuple[SplitCDF, ...]
    weight: Fraction | None = None

    @property
    def size(self) -> int:
        return self.stop - self.start


@dataclass(frozen=True, slots=True)
class WeightIndex:
    root: IndexNode | None
    size: int
    max_quota: int

    def coefficient(self, quota: int) -> Fraction:
        _check_quota(self, quota)
        return Fraction(1) if self.root is None else self.root.elementary[quota]


@dataclass(frozen=True, slots=True)
class SampleNode:
    """Immutable sample subtree; an empty sample subtree is represented by None."""

    count: int
    left: SampleNode | None = None
    right: SampleNode | None = None


@dataclass(frozen=True, slots=True)
class SampleHandle:
    """Bind an immutable sample root to the exact WeightIndex that defines its law."""

    index: WeightIndex
    root: SampleNode | None

    @property
    def count(self) -> int:
        return 0 if self.root is None else self.root.count


@dataclass(slots=True)
class BuildStats:
    index_nodes: int = 0
    coefficient_products: int = 0
    cdf_rows: int = 0
    cdf_entries: int = 0


@dataclass(slots=True)
class ResizeStats:
    """Instrumented work, excluding validation and output serialization.

    visits counts only sample nodes whose quota actually changes.
    cdf_comparisons counts comparisons in the bounded binary searches.
    random_draws counts calls to randrange, not the random bits it consumes.
    """

    visits: int = 0
    cdf_searches: int = 0
    cdf_comparisons: int = 0
    allocations: int = 0
    random_draws: int = 0
    changed_leaves: int = 0


@dataclass(frozen=True, slots=True)
class ResizeResult:
    sample: SampleHandle
    added: tuple[int, ...]
    removed: tuple[int, ...]
    stats: ResizeStats

    @property
    def root(self) -> SampleNode | None:
        """Internal root, exposed for persistence checks; use sample for later operations."""
        return self.sample.root


def _positive_rational(value: Rational) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("weights must be positive integers or Fraction values")
    answer = Fraction(value)
    if answer <= 0:
        raise ValueError("weights must be strictly positive")
    return answer


def _integer(value: int, what: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{what} must be an integer")
    return value


def _check_quota(index: WeightIndex, quota: int) -> None:
    _integer(quota, "quota")
    if not 0 <= quota <= index.max_quota:
        raise ValueError(f"quota must lie in [0, {index.max_quota}]")


def count(root: SampleNode | SampleHandle | None) -> int:
    return 0 if root is None else root.count


def _checked_root(index: WeightIndex, handle: SampleHandle | None) -> SampleNode | None:
    # None denotes a fresh empty sample and is lawful under every weight index.
    if handle is None:
        return None
    if not isinstance(handle, SampleHandle):
        raise TypeError("pass a SampleHandle, not an unbound internal SampleNode")
    if handle.index is not index:
        raise ValueError("sample and WeightIndex differ; reweighting requires a fresh sample or valid repair")
    return handle.root


def _integer_cdf(low: int, masses: list[Fraction]) -> SplitCDF:
    denominator = 1
    for mass in masses:
        denominator = lcm(denominator, mass.denominator)
    integral = [mass.numerator * (denominator // mass.denominator) for mass in masses]
    common = 0
    for mass in integral:
        common = gcd(common, mass)
    cumulative: list[int] = []
    total = 0
    for mass in integral:
        total += mass // common
        cumulative.append(total)
    return SplitCDF(low, tuple(cumulative))


def _leaf(position: int, weight: Fraction, cap: int, stats: BuildStats) -> IndexNode:
    stats.index_nodes += 1
    elementary = (Fraction(1), weight) if cap else (Fraction(1),)
    return IndexNode(position, position + 1, None, None, elementary, (), weight)


def _join_index(left: IndexNode, right: IndexNode, cap: int, stats: BuildStats) -> IndexNode:
    size = left.size + right.size
    elementary: list[Fraction] = []
    splits: list[SplitCDF] = []
    for quota in range(min(cap, size) + 1):
        low = max(0, quota - right.size)
        high = min(quota, left.size)
        masses = [
            left.elementary[j] * right.elementary[quota - j]
            for j in range(low, high + 1)
        ]
        elementary.append(sum(masses, Fraction(0)))
        splits.append(_integer_cdf(low, masses))
        stats.coefficient_products += len(masses)
        stats.cdf_rows += 1
        stats.cdf_entries += len(masses)
    stats.index_nodes += 1
    return IndexNode(left.start, right.stop, left, right, tuple(elementary), tuple(splits))


def build(
    weights: Sequence[Rational],
    max_quota: int | None = None,
    *,
    stats: BuildStats | None = None,
) -> WeightIndex:
    """Build a fixed balanced index, truncating coefficients at max_quota.

    If max_quota is omitted, all quotas through n are supported.  This uses
    O(n^2) arithmetic/storage in the worst case.  Specify a small cap S for
    the O(n*S) bounded-quota index.  An empty population is supported.
    """
    values = tuple(_positive_rational(value) for value in weights)
    n = len(values)
    cap = n if max_quota is None else _integer(max_quota, "max_quota")
    if cap < 0:
        raise ValueError("max_quota must be nonnegative")
    cap = min(cap, n)
    work = BuildStats() if stats is None else stats

    def visit(start: int, stop: int) -> IndexNode:
        if stop - start == 1:
            return _leaf(start, values[start], cap, work)
        middle = (start + stop) // 2
        return _join_index(visit(start, middle), visit(middle, stop), cap, work)

    return WeightIndex(None if n == 0 else visit(0, n), n, cap)


def reweight(
    index: WeightIndex,
    position: int,
    weight: Rational,
    *,
    stats: BuildStats | None = None,
) -> WeightIndex:
    """Persistently replace one weight, sharing every off-path index subtree.

    The split tables on the path are rebuilt.  This changes the target
    sampling law; an old sample is NOT automatically refreshed.  Draw a
    fresh sample from this returned index unless a separate valid weight
    coupling is supplied.
    """
    _integer(position, "position")
    if not 0 <= position < index.size:
        raise IndexError("weight position out of range")
    value = _positive_rational(weight)
    work = BuildStats() if stats is None else stats

    def visit(node: IndexNode) -> IndexNode:
        if node.size == 1:
            return node if node.weight == value else _leaf(node.start, value, index.max_quota, work)
        assert node.left is not None and node.right is not None
        if position < node.left.stop:
            left = visit(node.left)
            if left is node.left:
                return node
            return _join_index(left, node.right, index.max_quota, work)
        right = visit(node.right)
        if right is node.right:
            return node
        return _join_index(node.left, right, index.max_quota, work)

    assert index.root is not None
    root = visit(index.root)
    return index if root is index.root else WeightIndex(root, index.size, index.max_quota)


def couple_left(
    source: SplitCDF,
    target: SplitCDF,
    old_left: int,
    delta: int,
    rng: Random,
    stats: ResizeStats,
) -> int:
    """Conditional randomized quantile coupling, using only exact integers.

    Write A for source mass before old_left, P for its mass, B for source
    total and D for target total.  Draw R uniformly in [0,P*D).  The answer
    is the first j with B*target_CDF[j] > A*D+R.  Product-weight split laws
    interlace, so only |delta|+1 possible left quotas need be searched.
    """
    low = max(target.low, old_left + min(0, delta))
    high = min(target.high, old_left + max(0, delta))
    if low > high:
        raise ValueError("incompatible source sample or quota transition")
    if low == high:
        return low
    before, atom = source.atom(old_left)
    source_total = source.total
    target_total = target.total
    threshold = before * target_total + rng.randrange(atom * target_total)
    stats.random_draws += 1
    stats.cdf_searches += 1
    lo = low - target.low
    hi = high - target.low
    while lo < hi:
        middle = (lo + hi) // 2
        stats.cdf_comparisons += 1
        if source_total * target.cumulative[middle] > threshold:
            hi = middle
        else:
            lo = middle + 1
    return target.low + lo


def resize(
    index: WeightIndex,
    source: SampleHandle | None,
    new_quota: int,
    rng: Random | None = None,
    *,
    stats: ResizeStats | None = None,
) -> ResizeResult:
    """Resize a product-weight sample under its unchanged weight index.

    If new_quota is larger, the result contains the old subset.  If it is
    smaller, it is contained in the old subset.  Exactly |new-old| IDs are
    returned in added/removed, in increasing ID order.  Unchanged child
    quotas preserve the exact same SampleNode pointer.

    Distributional precondition: root has the product-weight law of its
    recorded count under index, with any randomness used by the caller's
    choice of new_quota independent of the source sample unless separately
    justified.  Structural validation is provided by validate_sample and
    is deliberately not performed on every logarithmic/output-sensitive
    operation.
    """
    _check_quota(index, new_quota)
    root = _checked_root(index, source)
    old_quota = count(root)
    _check_quota(index, old_quota)
    work = ResizeStats() if stats is None else stats
    random_source = Random() if rng is None else rng
    added: list[int] = []
    removed: list[int] = []

    def visit(node: IndexNode, old: SampleNode | None, target_count: int) -> SampleNode | None:
        source_count = count(old)
        if source_count == target_count:
            return old
        work.visits += 1
        if node.size == 1:
            work.changed_leaves += 1
            if target_count == 0:
                removed.append(node.start)
                return None
            added.append(node.start)
            work.allocations += 1
            return SampleNode(1)

        assert node.left is not None and node.right is not None
        old_left = None if old is None else old.left
        old_right = None if old is None else old.right
        j = count(old_left)
        target_left = couple_left(
            node.splits[source_count],
            node.splits[target_count],
            j,
            target_count - source_count,
            random_source,
            work,
        )
        new_left = visit(node.left, old_left, target_left)
        new_right = visit(node.right, old_right, target_count - target_left)
        if target_count == 0:
            return None
        work.allocations += 1
        return SampleNode(target_count, new_left, new_right)

    new_root = root if index.root is None else visit(index.root, root, new_quota)
    handle = source if source is not None and new_root is root else SampleHandle(index, new_root)
    return ResizeResult(handle, tuple(added), tuple(removed), work)


def sample(
    index: WeightIndex,
    quota: int,
    rng: Random | None = None,
    *,
    stats: ResizeStats | None = None,
) -> SampleHandle:
    """Draw a fresh exact product-weight sample by resizing the empty set."""
    return resize(index, None, quota, rng, stats=stats).sample


def contains(index: WeightIndex, selected_sample: SampleHandle | None, identifier: int) -> bool:
    """Return membership of identifier in [0,n), in O(log(n+1)) time."""
    selected = _checked_root(index, selected_sample)
    _integer(identifier, "identifier")
    if not 0 <= identifier < index.size:
        raise IndexError("identifier out of range")
    node = index.root
    while node is not None and selected is not None:
        if node.size == 1:
            return True
        assert node.left is not None and node.right is not None
        if identifier < node.left.stop:
            node, selected = node.left, selected.left
        else:
            node, selected = node.right, selected.right
    return False


def rank(index: WeightIndex, selected_sample: SampleHandle | None, before_id: int) -> int:
    """Count selected identifiers strictly below before_id, where 0 <= before_id <= n.

    Thus rank(..., 0) is zero and rank(..., n) is the sample quota.
    Time is O(log(n+1)); no sample nodes are allocated.
    """
    selected = _checked_root(index, selected_sample)
    _integer(before_id, "before_id")
    if not 0 <= before_id <= index.size:
        raise IndexError("rank boundary out of range")
    answer = 0
    node = index.root
    while node is not None and selected is not None:
        if before_id <= node.start:
            return answer
        if node.stop <= before_id:
            return answer + selected.count
        assert node.left is not None and node.right is not None
        if before_id <= node.left.stop:
            node, selected = node.left, selected.left
        else:
            answer += count(selected.left)
            node, selected = node.right, selected.right
    return answer


def select(index: WeightIndex, selected_sample: SampleHandle | None, zero_based_rank: int) -> int:
    """Return the identifier of the selected record at a zero-based rank.

    Requires 0 <= zero_based_rank < sample quota.  Time is O(log(n+1));
    no sample nodes are allocated.  Selecting from an empty sample raises
    IndexError.
    """
    selected = _checked_root(index, selected_sample)
    _integer(zero_based_rank, "zero_based_rank")
    if not 0 <= zero_based_rank < count(selected):
        raise IndexError("selection rank out of range")
    node = index.root
    assert node is not None and selected is not None
    remainder = zero_based_rank
    while node.size > 1:
        assert node.left is not None and node.right is not None
        left_count = count(selected.left)
        if remainder < left_count:
            node, selected = node.left, selected.left
        else:
            remainder -= left_count
            node, selected = node.right, selected.right
        assert selected is not None
    return node.start


def enumerate_ids(index: WeightIndex, selected_sample: SampleHandle | None) -> Iterator[int]:
    """Yield selected identifiers in increasing order; no index scan."""
    root = _checked_root(index, selected_sample)
    def visit(node: IndexNode, selected: SampleNode | None) -> Iterator[int]:
        if selected is None:
            return
        if node.size == 1:
            yield node.start
            return
        assert node.left is not None and node.right is not None
        yield from visit(node.left, selected.left)
        yield from visit(node.right, selected.right)

    if index.root is not None:
        yield from visit(index.root, root)


def weights(index: WeightIndex) -> tuple[Fraction, ...]:
    """Materialize weights for checking or serialization, in O(n) time."""
    answer: list[Fraction] = []

    def visit(node: IndexNode) -> None:
        if node.size == 1:
            assert node.weight is not None
            answer.append(node.weight)
        else:
            assert node.left is not None and node.right is not None
            visit(node.left)
            visit(node.right)

    if index.root is not None:
        visit(index.root)
    return tuple(answer)


def validate_sample(index: WeightIndex, selected_sample: SampleHandle | None) -> None:
    """Check structural sample invariants; this does not prove its random law."""
    root = _checked_root(index, selected_sample)
    def visit(node: IndexNode, selected: SampleNode | None) -> int:
        if selected is None:
            return 0
        if not 1 <= selected.count <= min(index.max_quota, node.size):
            raise AssertionError("invalid sample count")
        if node.size == 1:
            if selected.count != 1 or selected.left is not None or selected.right is not None:
                raise AssertionError("invalid selected leaf")
            return 1
        assert node.left is not None and node.right is not None
        total = visit(node.left, selected.left) + visit(node.right, selected.right)
        if total != selected.count:
            raise AssertionError("parent count differs from child count sum")
        return total

    if index.root is None:
        if root is not None:
            raise AssertionError("nonempty sample from empty population")
        return
    visit(index.root, root)


def validate_index(index: WeightIndex) -> None:
    """Slow exact coefficient/CDF verification intended for tests."""
    def visit(node: IndexNode) -> None:
        if len(node.elementary) != min(index.max_quota, node.size) + 1:
            raise AssertionError("wrong coefficient truncation")
        if node.size == 1:
            if node.left is not None or node.right is not None or node.splits:
                raise AssertionError("invalid index leaf")
            if node.elementary[0] != 1 or node.weight is None or node.weight <= 0:
                raise AssertionError("invalid leaf coefficient")
            if index.max_quota and node.elementary[1] != node.weight:
                raise AssertionError("leaf weight mismatch")
            return
        assert node.left is not None and node.right is not None
        if node.left.start != node.start or node.right.stop != node.stop or node.left.stop != node.right.start:
            raise AssertionError("invalid position partition")
        if abs(node.left.size - node.right.size) > 1:
            raise AssertionError("unbalanced position partition")
        visit(node.left)
        visit(node.right)
        for quota, row in zip(range(len(node.elementary)), node.splits):
            expected = [
                node.left.elementary[j] * node.right.elementary[quota - j]
                for j in range(max(0, quota - node.right.size), min(quota, node.left.size) + 1)
            ]
            total = sum(expected, Fraction(0))
            if total != node.elementary[quota]:
                raise AssertionError("coefficient convolution mismatch")
            if row.low != max(0, quota - node.right.size) or len(row.cumulative) != len(expected):
                raise AssertionError("CDF support mismatch")
            previous = 0
            for mass, cumulative in zip(expected, row.cumulative):
                if cumulative <= previous or Fraction(cumulative - previous, row.total) != mass / total:
                    raise AssertionError("CDF probability mismatch")
                previous = cumulative

    if index.root is None:
        if index.size or index.max_quota:
            raise AssertionError("invalid empty index")
    else:
        if index.root.start != 0 or index.root.stop != index.size:
            raise AssertionError("index root size mismatch")
        visit(index.root)


if __name__ == "__main__":
    generator = Random(20261203)
    index = build([1, 2, 4, 8, 16, 32, 64, 128], max_quota=8)
    original = sample(index, 3, generator)
    grown = resize(index, original, 5, generator)
    shrunk = resize(index, grown.sample, 2, generator)
    print("original:", list(enumerate_ids(index, original)))
    print("grown:", list(enumerate_ids(index, grown.sample)), "added:", grown.added)
    print("shrunk:", list(enumerate_ids(index, shrunk.sample)), "removed:", shrunk.removed)
    print("original remains:", list(enumerate_ids(index, original)))
