"""Persistent top-k membership under key-range positive affine actions.

The logical version consists of two immutable key-ordered AVL trees.  The
selected tree contains exactly the k smallest (score, key) pairs.  A batch
changes both trees first, then exchanges the selected maximum and outside
minimum until the partition is restored.  Every exchange is a final
membership change; no intermediate transaction state is published.

Ordinary scores and affine coefficients are exact integers or fractions.Fraction.
Scores may also implement exact ordered arithmetic (for example lazy clocks).
Numeric floating-point arguments are rejected.  Actions require a > 0:
non-strict numeric actions do not preserve stable-key tie breaking.

Structural bounds count arithmetic/comparison operations, not integer bit
complexity, output enumeration, or reclamation of discarded versions.
The implementation uses only the Python standard library.
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
from fractions import Fraction
from typing import Any, Iterable, Iterator, Mapping, Optional, Union

Rational = Union[int, Fraction]
Score = Any
Pair = tuple[Score, int]
ONE = Fraction(1)
ZERO = Fraction(0)


def _rational(value: Rational) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("use an integer or Fraction; float priorities are not exact")
    return Fraction(value)


def _score(value: Score) -> Score:
    if isinstance(value, (bool, float)):
        raise TypeError("scores must support exact arithmetic; use Fraction for rationals")
    return value


def _key(key: int) -> int:
    if isinstance(key, bool) or not isinstance(key, int):
        raise TypeError("keys must be integers")
    return key


@dataclass
class Stats:
    """Counts cover the operation itself, excluding later verification."""

    node_visits: int = 0
    allocated_nodes: int = 0
    tagged_nodes: int = 0
    extrema_comparisons: int = 0
    swaps: int = 0
    range_actions: int = 0
    point_assignments: int = 0
    dense_rebuilds: int = 0
    dense_items: int = 0
    dense_selection_comparisons: int = 0

    def to_dict(self) -> dict[str, int]:
        return asdict(self)


@dataclass(frozen=True, slots=True)
class Node:
    key: int
    score: Score
    left: Optional["Node"]
    right: Optional["Node"]
    height: int
    size: int
    minimum: Pair
    maximum: Pair
    first_key: int
    last_key: int
    lazy_a: Fraction = ONE
    lazy_b: Fraction = ZERO


def _height(node: Optional[Node]) -> int:
    return node.height if node else 0


def _size(node: Optional[Node]) -> int:
    return node.size if node else 0


def _make(key: int, score: Score, left: Optional[Node],
          right: Optional[Node], stats: Stats) -> Node:
    pair = (score, key)
    low, high = pair, pair
    if left is not None:
        low, high = min(low, left.minimum), max(high, left.maximum)
    if right is not None:
        low, high = min(low, right.minimum), max(high, right.maximum)
    stats.allocated_nodes += 1
    return Node(key, score, left, right,
                1 + max(_height(left), _height(right)),
                1 + _size(left) + _size(right), low, high,
                left.first_key if left else key,
                right.last_key if right else key)


def _act(node: Optional[Node], a: Fraction, b: Fraction,
         stats: Stats) -> Optional[Node]:
    if node is None or (a == 1 and b == 0):
        return node
    stats.allocated_nodes += 1
    stats.tagged_nodes += 1
    return Node(node.key, a * node.score + b, node.left, node.right,
                node.height, node.size,
                (a * node.minimum[0] + b, node.minimum[1]),
                (a * node.maximum[0] + b, node.maximum[1]),
                node.first_key, node.last_key,
                a * node.lazy_a, a * node.lazy_b + b)


def _push(node: Node, stats: Stats) -> Node:
    if node.lazy_a == 1 and node.lazy_b == 0:
        return node
    left = _act(node.left, node.lazy_a, node.lazy_b, stats)
    right = _act(node.right, node.lazy_a, node.lazy_b, stats)
    return _make(node.key, node.score, left, right, stats)


def _rotate_left(node: Node, stats: Stats) -> Node:
    node = _push(node, stats)
    assert node.right is not None
    right = _push(node.right, stats)
    lower = _make(node.key, node.score, node.left, right.left, stats)
    return _make(right.key, right.score, lower, right.right, stats)


def _rotate_right(node: Node, stats: Stats) -> Node:
    node = _push(node, stats)
    assert node.left is not None
    left = _push(node.left, stats)
    lower = _make(node.key, node.score, left.right, node.right, stats)
    return _make(left.key, left.score, left.left, lower, stats)


def _balance(node: Node, stats: Stats) -> Node:
    balance = _height(node.left) - _height(node.right)
    if balance > 1:
        assert node.left is not None
        left = node.left
        if _height(left.left) < _height(left.right):
            left = _rotate_left(left, stats)
            node = _make(node.key, node.score, left, node.right, stats)
        return _rotate_right(node, stats)
    if balance < -1:
        assert node.right is not None
        right = node.right
        if _height(right.right) < _height(right.left):
            right = _rotate_right(right, stats)
            node = _make(node.key, node.score, node.left, right, stats)
        return _rotate_left(node, stats)
    return node


def _insert(node: Optional[Node], key: int, score: Score,
            stats: Stats) -> Node:
    if node is None:
        return _make(key, score, None, None, stats)
    stats.node_visits += 1
    node = _push(node, stats)
    if key < node.key:
        left = _insert(node.left, key, score, stats)
        node = _make(node.key, node.score, left, node.right, stats)
    elif key > node.key:
        right = _insert(node.right, key, score, stats)
        node = _make(node.key, node.score, node.left, right, stats)
    else:
        raise KeyError("duplicate key")
    return _balance(node, stats)


def _pop_first(node: Node, stats: Stats) -> tuple[int, Score, Optional[Node]]:
    stats.node_visits += 1
    node = _push(node, stats)
    if node.left is None:
        return node.key, node.score, node.right
    key, score, left = _pop_first(node.left, stats)
    rest = _balance(_make(node.key, node.score, left, node.right, stats), stats)
    return key, score, rest


def _delete(node: Optional[Node], key: int, stats: Stats) -> Optional[Node]:
    if node is None:
        raise KeyError(key)
    stats.node_visits += 1
    node = _push(node, stats)
    if key < node.key:
        left = _delete(node.left, key, stats)
        return _balance(_make(node.key, node.score, left, node.right, stats), stats)
    if key > node.key:
        right = _delete(node.right, key, stats)
        return _balance(_make(node.key, node.score, node.left, right, stats), stats)
    if node.left is None:
        return node.right
    if node.right is None:
        return node.left
    successor, score, right = _pop_first(node.right, stats)
    return _balance(_make(successor, score, node.left, right, stats), stats)


def _contains(node: Optional[Node], key: int, stats: Optional[Stats] = None) -> bool:
    while node is not None:
        if stats is not None:
            stats.node_visits += 1
        if key == node.key:
            return True
        node = node.left if key < node.key else node.right
    return False


def _assign(node: Optional[Node], key: int, score: Score,
            stats: Stats) -> Node:
    if node is None:
        raise KeyError(key)
    stats.node_visits += 1
    node = _push(node, stats)
    if key < node.key:
        return _make(node.key, node.score, _assign(node.left, key, score, stats),
                     node.right, stats)
    if key > node.key:
        return _make(node.key, node.score, node.left,
                     _assign(node.right, key, score, stats), stats)
    return _make(key, score, node.left, node.right, stats)


def _range_affine(node: Optional[Node], lo: int, hi: int,
                  a: Fraction, b: Fraction, stats: Stats) -> Optional[Node]:
    if node is None or lo == hi or (a == 1 and b == 0):
        return node
    stats.node_visits += 1
    if hi <= node.first_key or node.last_key < lo:
        return node
    if lo <= node.first_key and node.last_key < hi:
        return _act(node, a, b, stats)
    node = _push(node, stats)
    left = _range_affine(node.left, lo, hi, a, b, stats)
    right = _range_affine(node.right, lo, hi, a, b, stats)
    score = a * node.score + b if lo <= node.key < hi else node.score
    return _make(node.key, score, left, right, stats)


def iter_items(root: Optional[Node]) -> Iterator[tuple[int, Score]]:
    """Enumerate any retained tree handle in key order; no node allocation."""
    def walk(node: Optional[Node], a: Fraction, b: Fraction):
        if node is None:
            return
        child_a, child_b = a * node.lazy_a, a * node.lazy_b + b
        yield from walk(node.left, child_a, child_b)
        yield node.key, a * node.score + b
        yield from walk(node.right, child_a, child_b)
    yield from walk(root, ONE, ZERO)


def _lookup(root: Optional[Node], key: int) -> Score:
    node, a, b = root, ONE, ZERO
    while node is not None:
        if key == node.key:
            return a * node.score + b
        a, b = a * node.lazy_a, a * node.lazy_b + b
        node = node.left if key < node.key else node.right
    raise KeyError(key)


def _rank(root: Optional[Node], key: int) -> int:
    result, node = 0, root
    while node is not None:
        if key <= node.key:
            node = node.left
        else:
            result += 1 + _size(node.left)
            node = node.right
    return result


def _select(root: Optional[Node], rank: int) -> tuple[int, Score]:
    if rank < 0 or rank >= _size(root):
        raise IndexError(rank)
    node, a, b = root, ONE, ZERO
    while node is not None:
        left_size = _size(node.left)
        if rank == left_size:
            return node.key, a * node.score + b
        a, b = a * node.lazy_a, a * node.lazy_b + b
        if rank < left_size:
            node = node.left
        else:
            rank -= left_size + 1
            node = node.right
    raise AssertionError("invalid stored sizes")


def _balanced_from_sorted(items: list[tuple[int, Score]], stats: Stats) -> Optional[Node]:
    def tree(lo: int, hi: int) -> Optional[Node]:
        if lo == hi:
            return None
        mid = (lo + hi) // 2
        key, score = items[mid]
        return _make(key, score, tree(lo, mid), tree(mid + 1, hi), stats)
    return tree(0, len(items))


def _linear_select(items: list[Pair], rank: int, stats: Stats) -> Pair:
    """Deterministic BFPRT selection; only groups of at most five are sorted."""
    def less(left: Pair, right: Pair) -> bool:
        stats.dense_selection_comparisons += 1
        return left < right

    def small_sorted(group: list[Pair]) -> list[Pair]:
        result: list[Pair] = []
        for value in group:
            position = len(result)
            result.append(value)
            while position and less(value, result[position - 1]):
                result[position] = result[position - 1]
                position -= 1
            result[position] = value
        return result

    if len(items) <= 5:
        return small_sorted(items)[rank]
    medians = []
    for start in range(0, len(items), 5):
        group = small_sorted(items[start:start + 5])
        medians.append(group[len(group) // 2])
    pivot = _linear_select(medians, len(medians) // 2, stats)
    lower, equal, upper = [], [], []
    for value in items:
        if less(value, pivot):
            lower.append(value)
        elif less(pivot, value):
            upper.append(value)
        else:
            equal.append(value)
    if rank < len(lower):
        return _linear_select(lower, rank, stats)
    if rank < len(lower) + len(equal):
        return pivot
    return _linear_select(upper, rank - len(lower) - len(equal), stats)


def _dense_repair(selected: Optional[Node], outside: Optional[Node], k: int,
                  stats: Stats):
    """Rebuild from transformed PRE-repair roots, retaining old membership."""
    left, right = list(iter_items(selected)), list(iter_items(outside))
    stats.node_visits += len(left) + len(right)
    stats.dense_items += len(left) + len(right)
    stats.dense_rebuilds += 1
    merged: list[tuple[int, Score, bool]] = []
    i, j = 0, 0
    while i < len(left) or j < len(right):
        if j == len(right) or (i < len(left) and left[i][0] < right[j][0]):
            key, score = left[i]
            merged.append((key, score, True))
            i += 1
        else:
            key, score = right[j]
            merged.append((key, score, False))
            j += 1
    assert 0 < k < len(merged)
    threshold = _linear_select([(score, key) for key, score, _ in merged], k - 1, stats)
    selected_items, outside_items, entered, exited = [], [], [], []
    for key, score, was_selected in merged:
        stats.dense_selection_comparisons += 1
        now_selected = (score, key) <= threshold
        (selected_items if now_selected else outside_items).append((key, score))
        if now_selected and not was_selected:
            entered.append(key)
        elif was_selected and not now_selected:
            exited.append(key)
    return (_balanced_from_sorted(selected_items, stats),
            _balanced_from_sorted(outside_items, stats), entered, exited)


@dataclass(frozen=True, slots=True)
class RangeAffine:
    """Apply score <- a*score+b to keys in [lo, hi), with a > 0."""
    lo: int
    hi: int
    a: Rational = 1
    b: Rational = 0

    def __post_init__(self):
        _key(self.lo)
        _key(self.hi)
        if self.lo > self.hi:
            raise ValueError("range endpoints are reversed")
        object.__setattr__(self, "a", _rational(self.a))
        object.__setattr__(self, "b", _rational(self.b))
        if self.a <= 0:
            raise ValueError("a must be strictly positive to preserve tie order")


@dataclass(frozen=True, slots=True)
class AllAffine:
    a: Rational = 1
    b: Rational = 0

    def __post_init__(self):
        object.__setattr__(self, "a", _rational(self.a))
        object.__setattr__(self, "b", _rational(self.b))
        if self.a <= 0:
            raise ValueError("a must be strictly positive")


@dataclass(frozen=True, slots=True)
class Assign:
    key: int
    score: Score

    def __post_init__(self):
        _key(self.key)
        object.__setattr__(self, "score", _score(self.score))


Operation = Union[RangeAffine, AllAffine, Assign]


@dataclass(frozen=True, slots=True)
class UpdateResult:
    version: "Version"
    entered: tuple[int, ...]
    exited: tuple[int, ...]
    stats: Stats


@dataclass(frozen=True, slots=True)
class Version:
    """A complete immutable top-k version on a fixed integer-key universe."""
    selected_root: Optional[Node]
    outside_root: Optional[Node]
    k: int
    n: int

    @classmethod
    def build(cls, values: Union[Mapping[int, Score],
                                Iterable[tuple[int, Score]]], k: int) -> "Version":
        if isinstance(k, bool) or not isinstance(k, int):
            raise TypeError("k must be an integer")
        pairs = list(values.items() if isinstance(values, Mapping) else values)
        checked = [(_key(key), _score(score)) for key, score in pairs]
        by_key = sorted(checked, key=lambda item: item[0])
        if any(by_key[i - 1][0] == by_key[i][0] for i in range(1, len(by_key))):
            raise ValueError("duplicate key")
        if not 0 <= k <= len(by_key):
            raise ValueError("k must lie between zero and the universe size")
        by_priority = sorted(by_key, key=lambda item: (item[1], item[0]))
        selected = sorted(by_priority[:k], key=lambda item: item[0])
        outside = sorted(by_priority[k:], key=lambda item: item[0])
        stats = Stats()

        return cls(_balanced_from_sorted(selected, stats),
                   _balanced_from_sorted(outside, stats), k, len(by_key))

    def fork(self) -> "Version":
        return self

    def selected_handle(self) -> Optional[Node]:
        return self.selected_root

    def selected_items(self) -> Iterator[tuple[int, Score]]:
        return iter_items(self.selected_root)

    def outside_items(self) -> Iterator[tuple[int, Score]]:
        return iter_items(self.outside_root)

    def selected_at(self, rank: int) -> tuple[int, Score]:
        if isinstance(rank, bool) or not isinstance(rank, int):
            raise TypeError("rank must be an integer")
        return _select(self.selected_root, rank)

    def selected_rank(self, key: int) -> int:
        """Number of selected keys strictly less than key."""
        return _rank(self.selected_root, _key(key))

    def contains_selected(self, key: int) -> bool:
        return _contains(self.selected_root, _key(key))

    def get(self, key: int) -> Score:
        key = _key(key)
        if _contains(self.selected_root, key):
            return _lookup(self.selected_root, key)
        return _lookup(self.outside_root, key)

    def materialize(self) -> dict[int, Score]:
        return dict(sorted((*self.selected_items(), *self.outside_items())))

    def transaction(self, operations: Iterable[Operation], *,
                    dense_fallback: bool = False) -> UpdateResult:
        """Commit a batch and return only its final membership changes.

        Default repair makes exactly D exchanges. With dense_fallback=True,
        a linear BFPRT rebuild caps repair at O(min(D log(n+2), n)) work;
        stats.swaps then counts just exchanges attempted before rebuilding.
        Changed-ID list order is intentionally unspecified.
        """
        selected, outside = self.selected_root, self.outside_root
        stats = Stats()
        for operation in operations:
            if isinstance(operation, RangeAffine):
                stats.range_actions += 1
                selected = _range_affine(selected, operation.lo, operation.hi,
                                         operation.a, operation.b, stats)
                outside = _range_affine(outside, operation.lo, operation.hi,
                                        operation.a, operation.b, stats)
            elif isinstance(operation, AllAffine):
                stats.range_actions += 1
                selected = _act(selected, operation.a, operation.b, stats)
                outside = _act(outside, operation.a, operation.b, stats)
            elif isinstance(operation, Assign):
                stats.point_assignments += 1
                if _contains(selected, operation.key, stats):
                    selected = _assign(selected, operation.key, operation.score, stats)
                elif _contains(outside, operation.key, stats):
                    outside = _assign(outside, operation.key, operation.score, stats)
                else:
                    raise KeyError(operation.key)
            else:
                raise TypeError("unknown operation")

        pre_repair_selected, pre_repair_outside = selected, outside
        entered: list[int] = []
        exited: list[int] = []
        while selected is not None and outside is not None:
            stats.extrema_comparisons += 1
            old_score, old_key = selected.maximum
            new_score, new_key = outside.minimum
            if (old_score, old_key) <= (new_score, new_key):
                break
            if dense_fallback and stats.swaps * (self.n + 1).bit_length() >= self.n:
                selected, outside, entered, exited = _dense_repair(
                    pre_repair_selected, pre_repair_outside, self.k, stats)
                break
            selected = _delete(selected, old_key, stats)
            outside = _delete(outside, new_key, stats)
            selected = _insert(selected, new_key, new_score, stats)
            outside = _insert(outside, old_key, old_score, stats)
            entered.append(new_key)
            exited.append(old_key)
            stats.swaps += 1
        return UpdateResult(Version(selected, outside, self.k, self.n),
                            tuple(entered), tuple(exited), stats)

    def affine(self, lo: int, hi: int, a: Rational = 1,
               b: Rational = 0) -> UpdateResult:
        return self.transaction((RangeAffine(lo, hi, a, b),))

    def assign(self, key: int, score: Score) -> UpdateResult:
        return self.transaction((Assign(key, score),))

    def transform_all(self, a: Rational = 1, b: Rational = 0) -> UpdateResult:
        return self.transaction((AllAffine(a, b),))

    def check_invariants(self) -> None:
        """Expensive independent structural checks; excluded from operation costs."""
        def check(node: Optional[Node]):
            if node is None:
                return (0, 0, None, None, None, None)
            lh, ls, lmin, lmax, lfirst, llast = check(node.left)
            rh, rs, rmin, rmax, rfirst, rlast = check(node.right)
            assert abs(lh - rh) <= 1
            assert node.height == 1 + max(lh, rh)
            assert node.size == 1 + ls + rs
            assert node.lazy_a > 0
            assert llast is None or llast < node.key
            assert rfirst is None or node.key < rfirst
            expected_first = lfirst if lfirst is not None else node.key
            expected_last = rlast if rlast is not None else node.key
            assert node.first_key == expected_first
            assert node.last_key == expected_last
            lows, highs = [(node.score, node.key)], [(node.score, node.key)]
            for low, high in ((lmin, lmax), (rmin, rmax)):
                if low is not None:
                    lows.append((node.lazy_a * low[0] + node.lazy_b, low[1]))
                    highs.append((node.lazy_a * high[0] + node.lazy_b, high[1]))
            assert node.minimum == min(lows)
            assert node.maximum == max(highs)
            return node.height, node.size, node.minimum, node.maximum, expected_first, expected_last

        check(self.selected_root)
        check(self.outside_root)
        selected = dict(self.selected_items())
        outside = dict(self.outside_items())
        assert selected.keys().isdisjoint(outside)
        assert len(selected) == self.k
        assert len(selected) + len(outside) == self.n
        if self.selected_root is not None and self.outside_root is not None:
            assert self.selected_root.maximum < self.outside_root.minimum


TurnoverIndex = Version
