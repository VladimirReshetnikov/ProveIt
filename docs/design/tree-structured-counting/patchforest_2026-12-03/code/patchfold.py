"""PatchFold: immutable sparse edits of an ordered monoid fold.

This executable is a path specialization, not the full PatchForest tree
inference backend.  No fast matrix multiplication or catalog theorem is
implemented here.  A fixed baseline array is indexed by a disjoint sparse
table.  Versions contain a persistent AVL tree of exactly the positions whose
values differ from the baseline.  Each node caches the product from its first
to its last edited position, including all intervening unchanged values.

For unit-cost monoid operations and equality, baseline preprocessing costs
O(n log(n+2)) time and space.  A version with k edits supports set, restore,
and interval folds in O(log(k+2)) time; set/restore allocate O(log(k+2)) nodes.
The full fold and a fork take O(1).  Interval restoration and copying an
interval from any version of the same baseline use AVL split/join and take
O(log(k_destination+k_source+2)) time and fresh nodes, independent of how many
edited positions the interval contains.  Retained old versions remain valid.
These bounds count index work and fresh nodes; reclaiming discarded histories
is a separate memory-management cost, including Python reference counting.

The supplied operation must be associative and have the supplied two-sided
identity.  Values must be immutable, and equality must identify semantic
equality to the baseline.  Floating-point matrix multiplication is not an
exact associative monoid; the tests instead use exact modular matrices.

Intervals are half-open [left, right).  All versions belong to one PatchFold
instance.  Different instances are deliberately not interchangeable, even
when their baseline values happen to be equal.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from typing import Callable, Generic, Iterable, Iterator, Optional, TypeVar

T = TypeVar("T")


@dataclass
class Counters:
    """Exact structural counts; these are not wall-clock benchmarks."""

    node_allocations: int = 0
    node_visits: int = 0
    joins: int = 0
    splits: int = 0
    rotations: int = 0
    base_queries: int = 0
    monoid_operations: int = 0
    value_tests: int = 0
    range_visits: int = 0
    forks: int = 0

    def snapshot(self) -> dict[str, int]:
        return asdict(self)


@dataclass(frozen=True, slots=True)
class _Summary(Generic[T]):
    first: int
    last: int
    value: T


@dataclass(frozen=True, slots=True)
class _Node(Generic[T]):
    key: int
    value: T
    left: Optional[_Node[T]]
    right: Optional[_Node[T]]
    height: int
    size: int
    first: int
    last: int
    aggregate: T


@dataclass(frozen=True, slots=True)
class Version(Generic[T]):
    """An immutable handle.  The cached aggregate belongs to this version."""

    _owner: object
    _root: Optional[_Node[T]]
    _aggregate: T

    @property
    def support_size(self) -> int:
        return 0 if self._root is None else self._root.size

    @property
    def height(self) -> int:
        return 0 if self._root is None else self._root.height


class PatchFold(Generic[T]):
    """A shared baseline and a fully persistent sparse ordered-fold index."""

    def __init__(
        self,
        baseline: Iterable[T],
        combine: Callable[[T, T], T],
        identity: T,
        equal: Optional[Callable[[T, T], bool]] = None,
    ) -> None:
        self.baseline = tuple(baseline)
        self.n = len(self.baseline)
        self.identity = identity
        self._combine = combine
        self._equal = equal if equal is not None else lambda x, y: x == y
        self._owner = object()
        self.counters = Counters()
        self._table: list[list[T]] = []
        # Level h has suffixes to the middle and prefixes from the middle of
        # blocks of size 2**(h+1).  A query uses its endpoints' highest xor bit.
        for h in range(0 if self.n < 2 else (self.n - 1).bit_length()):
            half = 1 << h
            block = half << 1
            row = list(self.baseline)
            for start in range(0, self.n, block):
                middle = min(start + half, self.n)
                end = min(start + block, self.n)
                for j in range(middle - 2, start - 1, -1):
                    row[j] = self._mul(self.baseline[j], row[j + 1])
                for j in range(middle + 1, end):
                    row[j] = self._mul(row[j - 1], self.baseline[j])
            self._table.append(row)
        self._base_total = self._base_range(0, self.n)
        self.preprocessing_counts = self.counters.snapshot()
        self.reset_counters()

    def reset_counters(self) -> None:
        self.counters = Counters()

    def _mul(self, a: T, b: T) -> T:
        self.counters.monoid_operations += 1
        return self._combine(a, b)

    def _eq(self, a: T, b: T) -> bool:
        self.counters.value_tests += 1
        return self._equal(a, b)

    @staticmethod
    def _height(node: Optional[_Node[T]]) -> int:
        return 0 if node is None else node.height

    @staticmethod
    def _size(node: Optional[_Node[T]]) -> int:
        return 0 if node is None else node.size

    def _check_version(self, version: Version[T]) -> None:
        if not isinstance(version, Version) or version._owner is not self._owner:
            raise ValueError("version belongs to a different PatchFold baseline")

    def _check_interval(self, left: int, right: int) -> None:
        if not 0 <= left <= right <= self.n:
            raise IndexError("expected 0 <= left <= right <= baseline length")

    def _check_position(self, position: int) -> None:
        if not 0 <= position < self.n:
            raise IndexError("position outside baseline")

    def _base_range(self, left: int, right: int) -> T:
        self.counters.base_queries += 1
        if left == right:
            return self.identity
        if right == left + 1:
            return self.baseline[left]
        h = (left ^ (right - 1)).bit_length() - 1
        return self._mul(self._table[h][left], self._table[h][right - 1])

    def baseline_fold(self, left: int = 0, right: Optional[int] = None) -> T:
        """Fold the original baseline on a half-open interval in O(1)."""
        if right is None:
            right = self.n
        self._check_interval(left, right)
        return self._base_range(left, right)

    def _concat_summary(
        self, a: Optional[_Summary[T]], b: Optional[_Summary[T]]
    ) -> Optional[_Summary[T]]:
        if a is None:
            return b
        if b is None:
            return a
        if not a.last < b.first:
            raise AssertionError("decorated summaries must be disjoint and ordered")
        middle = self._base_range(a.last + 1, b.first)
        return _Summary(a.first, b.last, self._mul(self._mul(a.value, middle), b.value))

    @staticmethod
    def _summary(node: Optional[_Node[T]]) -> Optional[_Summary[T]]:
        if node is None:
            return None
        return _Summary(node.first, node.last, node.aggregate)

    def _make(
        self, key: int, value: T, left: Optional[_Node[T]], right: Optional[_Node[T]]
    ) -> _Node[T]:
        self.counters.node_allocations += 1
        summary = self._concat_summary(self._summary(left), _Summary(key, key, value))
        summary = self._concat_summary(summary, self._summary(right))
        assert summary is not None
        return _Node(
            key, value, left, right,
            1 + max(self._height(left), self._height(right)),
            1 + self._size(left) + self._size(right),
            summary.first, summary.last, summary.value,
        )

    def _balance(
        self, key: int, value: T, left: Optional[_Node[T]], right: Optional[_Node[T]]
    ) -> _Node[T]:
        hl, hr = self._height(left), self._height(right)
        if hl > hr + 1:
            assert left is not None
            if self._height(left.left) >= self._height(left.right):
                self.counters.rotations += 1
                return self._make(
                    left.key, left.value, left.left,
                    self._make(key, value, left.right, right),
                )
            pivot = left.right
            assert pivot is not None
            self.counters.rotations += 2
            return self._make(
                pivot.key, pivot.value,
                self._make(left.key, left.value, left.left, pivot.left),
                self._make(key, value, pivot.right, right),
            )
        if hr > hl + 1:
            assert right is not None
            if self._height(right.right) >= self._height(right.left):
                self.counters.rotations += 1
                return self._make(
                    right.key, right.value,
                    self._make(key, value, left, right.left), right.right,
                )
            pivot = right.left
            assert pivot is not None
            self.counters.rotations += 2
            return self._make(
                pivot.key, pivot.value,
                self._make(key, value, left, pivot.left),
                self._make(right.key, right.value, pivot.right, right.right),
            )
        return self._make(key, value, left, right)

    def _join(
        self, left: Optional[_Node[T]], key: int, value: T, right: Optional[_Node[T]]
    ) -> _Node[T]:
        """AVL join with a separator; recursive cost is a height difference."""
        self.counters.joins += 1
        hl, hr = self._height(left), self._height(right)
        if hl > hr + 1:
            assert left is not None
            tail = self._join(left.right, key, value, right)
            return self._balance(left.key, left.value, left.left, tail)
        if hr > hl + 1:
            assert right is not None
            head = self._join(left, key, value, right.left)
            return self._balance(right.key, right.value, head, right.right)
        return self._make(key, value, left, right)

    def _split_lt(
        self, root: Optional[_Node[T]], bound: int
    ) -> tuple[Optional[_Node[T]], Optional[_Node[T]]]:
        """Return (< bound, >= bound), sharing all untouched subtrees."""
        self.counters.splits += 1
        if root is None:
            return None, None
        if bound <= root.first:
            return None, root
        if bound > root.last:
            return root, None
        self.counters.node_visits += 1
        if root.key < bound:
            near, far = self._split_lt(root.right, bound)
            return self._join(root.left, root.key, root.value, near), far
        near, far = self._split_lt(root.left, bound)
        return near, self._join(far, root.key, root.value, root.right)

    def _pop_min(self, root: _Node[T]) -> tuple[_Node[T], Optional[_Node[T]]]:
        self.counters.node_visits += 1
        if root.left is None:
            return root, root.right
        minimum, rest = self._pop_min(root.left)
        return minimum, self._balance(root.key, root.value, rest, root.right)

    def _pop_max(self, root: _Node[T]) -> tuple[_Node[T], Optional[_Node[T]]]:
        self.counters.node_visits += 1
        if root.right is None:
            return root, root.left
        maximum, rest = self._pop_max(root.right)
        return maximum, self._balance(root.key, root.value, root.left, rest)

    def _concat(
        self, left: Optional[_Node[T]], right: Optional[_Node[T]]
    ) -> Optional[_Node[T]]:
        if left is None:
            return right
        if right is None:
            return left
        if not left.last < right.first:
            raise AssertionError("AVL concatenation requires separated key ranges")
        if left.height >= right.height:
            pivot, rest = self._pop_max(left)
            return self._join(rest, pivot.key, pivot.value, right)
        pivot, rest = self._pop_min(right)
        return self._join(left, pivot.key, pivot.value, rest)

    def _set(self, root: Optional[_Node[T]], key: int, value: T) -> _Node[T]:
        self.counters.node_visits += 1
        if root is None:
            return self._make(key, value, None, None)
        if key == root.key:
            if self._eq(value, root.value):
                return root
            return self._make(key, value, root.left, root.right)
        if key < root.key:
            child = self._set(root.left, key, value)
            if child is root.left:
                return root
            return self._balance(root.key, root.value, child, root.right)
        child = self._set(root.right, key, value)
        if child is root.right:
            return root
        return self._balance(root.key, root.value, root.left, child)

    def _delete(self, root: Optional[_Node[T]], key: int) -> Optional[_Node[T]]:
        self.counters.node_visits += 1
        if root is None:
            return None
        if key == root.key:
            return self._concat(root.left, root.right)
        if key < root.key:
            child = self._delete(root.left, key)
            if child is root.left:
                return root
            return self._balance(root.key, root.value, child, root.right)
        child = self._delete(root.right, key)
        if child is root.right:
            return root
        return self._balance(root.key, root.value, root.left, child)

    def _close_summary(self, summary: Optional[_Summary[T]], left: int, right: int) -> T:
        if summary is None:
            return self._base_range(left, right)
        prefix = self._base_range(left, summary.first)
        suffix = self._base_range(summary.last + 1, right)
        return self._mul(self._mul(prefix, summary.value), suffix)

    def _version(self, root: Optional[_Node[T]]) -> Version[T]:
        total = self._base_total if root is None else self._close_summary(self._summary(root), 0, self.n)
        return Version(self._owner, root, total)

    def empty(self) -> Version[T]:
        """The unchanged baseline, in O(1) time and space."""
        return Version(self._owner, None, self._base_total)

    def fork(self, version: Version[T]) -> Version[T]:
        """A distinct immutable handle sharing the entire version, in O(1)."""
        self._check_version(version)
        self.counters.forks += 1
        return Version(self._owner, version._root, version._aggregate)

    def fold(self, version: Version[T]) -> T:
        """Read the cached complete ordered product in O(1)."""
        self._check_version(version)
        return version._aggregate

    def set(self, version: Version[T], position: int, value: T) -> Version[T]:
        """Replace one value.  Equality with the baseline removes its patch."""
        self._check_version(version)
        self._check_position(position)
        if self._eq(value, self.baseline[position]):
            root = self._delete(version._root, position)
        else:
            root = self._set(version._root, position, value)
        return version if root is version._root else self._version(root)

    def restore(self, version: Version[T], position: int) -> Version[T]:
        self._check_version(version)
        self._check_position(position)
        root = self._delete(version._root, position)
        return version if root is version._root else self._version(root)

    def restore_interval(self, version: Version[T], left: int, right: int) -> Version[T]:
        """Restore an interval without enumerating the patches it removes."""
        self._check_version(version)
        self._check_interval(left, right)
        if left == right or version._root is None:
            return version
        if left == 0 and right == self.n:
            return self.empty()
        before, tail = self._split_lt(version._root, left)
        _, after = self._split_lt(tail, right)
        return self._version(self._concat(before, after))

    def copy_interval(
        self, destination: Version[T], source: Version[T], left: int, right: int
    ) -> Version[T]:
        """Copy source[left:right] into destination, sharing the middle tree.

        Both operands must have the same immutable baseline.  Baseline-valued
        cells in source overwrite destination patches too; this is assignment
        of an interval, not union of two patch sets.
        """
        self._check_version(destination)
        self._check_version(source)
        self._check_interval(left, right)
        if left == right or destination is source:
            return destination
        if left == 0 and right == self.n:
            return self.fork(source)
        before, tail = self._split_lt(destination._root, left)
        _, after = self._split_lt(tail, right)
        _, source_tail = self._split_lt(source._root, left)
        middle, _ = self._split_lt(source_tail, right)
        return self._version(self._concat(self._concat(before, middle), after))

    def _range_summary(
        self, root: Optional[_Node[T]], left: int, right: int
    ) -> Optional[_Summary[T]]:
        if root is None:
            return None
        self.counters.range_visits += 1
        if root.last < left or root.first >= right:
            return None
        if left <= root.first and root.last < right:
            return self._summary(root)
        answer = self._range_summary(root.left, left, right)
        if left <= root.key < right:
            answer = self._concat_summary(answer, _Summary(root.key, root.key, root.value))
        return self._concat_summary(answer, self._range_summary(root.right, left, right))

    def range_fold(self, version: Version[T], left: int, right: int) -> T:
        """An ordered subinterval fold, with no AVL node allocations."""
        self._check_version(version)
        self._check_interval(left, right)
        if left == right:
            return self.identity
        if left == 0 and right == self.n:
            return version._aggregate
        return self._close_summary(self._range_summary(version._root, left, right), left, right)

    def patches(self, version: Version[T]) -> Iterator[tuple[int, T]]:
        """Enumerate the k actual edits, in order; this costs O(k)."""
        self._check_version(version)
        stack: list[_Node[T]] = []
        current = version._root
        while stack or current is not None:
            while current is not None:
                stack.append(current)
                current = current.left
            current = stack.pop()
            yield current.key, current.value
            current = current.right

    def materialize(self, version: Version[T]) -> list[T]:
        """Explicitly produce all n values; output-size time is intentional."""
        result = list(self.baseline)
        for position, value in self.patches(version):
            result[position] = value
        return result


if __name__ == "__main__":
    # Strings make noncommutativity visible without matrix notation.
    index = PatchFold(tuple("abcdef"), lambda a, b: a + b, "")
    base = index.empty()
    first = index.set(base, 1, "X")
    second = index.set(first, 4, "Y")
    third = index.copy_interval(second, base, 0, 3)
    print("base:", index.fold(base))
    print("first:", index.fold(first))
    print("second:", index.fold(second))
    print("copy baseline [0,3):", index.fold(third))
    print("second [1,5):", index.range_fold(second, 1, 5))
    print("actual edits:", second.support_size)
