"""Persistent exact bit masks represented by their change boundaries.

A ``Mask(n, first, root)`` represents a bit vector on positions ``0 .. n-1``.
``first`` is its bit at position zero.  The AVL set contains exactly the
integers ``b`` in ``1 .. n-1`` where the bit changes between ``b-1`` and ``b``.
The empty vector is represented with ``first=False`` and no boundaries.

All nodes and masks are immutable.  AVL split/join share unchanged subtrees.
There are no random priorities, hash fingerprints, or deferred edit stacks.
Arithmetic is exact; the complexity model counts O(log(n+1))-bit integers as
words.  Python's integer cost must be charged separately for unbounded n.

Public mask operations
----------------------
``from_sorted_boundaries(n, first, boundaries)``: linear-time construction.
``uniform(n, value)`` / ``complement(mask)``: constant-time handles.
``bit(mask, i)``: the bit at i.
``prefix_mass(mask, x)``: number of one bits in [0,x).
``mass(mask, l, r)``: number of one bits in [l,r).
``select_one(mask, k)``: position of the zero-based k-th one bit.
``select_run(mask, k)``: endpoints of the zero-based k-th one-run.
``iter_runs(mask, l=0, r=None)``: maximal one-runs clipped to [l,r).
``run_count(mask)`` / ``total_mass(mask)``: constant-time whole-mask queries.
``splice(target, source, l, r)``: copy source[l:r] into target[l:r].

If masks have b boundaries, bit/rank/select take O(log(b+2)); whole-mask
enumeration takes O(r+1) for r one-runs.  A splice costs
O(log(b_target+2) + log(b_source+2)) time and new nodes, with a constant-time
fast path for an empty range or a whole-mask replacement.

``Stats`` is optional, operation-local instrumentation.  ``visits`` counts
nonempty-node inspections made by recursive tree routines and queries;
``allocations`` counts new AVL nodes.  These are deterministic work counters,
not timing measurements.  A visit may count a node more than once if separate
primitive routines inspect it.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable, Iterator, Optional, Sequence


@dataclass(slots=True)
class Stats:
    visits: int = 0
    allocations: int = 0

    def clear(self) -> None:
        self.visits = 0
        self.allocations = 0


@dataclass(frozen=True, slots=True, eq=False)
class Node:
    key: int
    left: Optional[Node]
    right: Optional[Node]
    height: int
    size: int
    alternating_sum: int
    minimum: int
    maximum: int


Tree = Optional[Node]


@dataclass(frozen=True, slots=True, eq=False)
class Mask:
    n: int
    first: bool
    root: Tree

    def __post_init__(self) -> None:
        if self.n < 0:
            raise ValueError("mask length must be nonnegative")
        if self.n == 0 and (self.first or self.root is not None):
            raise ValueError("the empty mask has no set bit or boundary")
        if self.root is not None:
            if self.root.minimum < 1 or self.root.maximum >= self.n:
                raise ValueError("boundary lies outside 1 .. n-1")


def _height(t: Tree) -> int:
    return 0 if t is None else t.height


def _size(t: Tree) -> int:
    return 0 if t is None else t.size


def _alt(t: Tree) -> int:
    return 0 if t is None else t.alternating_sum


def _visit(stats: Optional[Stats]) -> None:
    if stats is not None:
        stats.visits += 1


def _make(key: int, left: Tree, right: Tree, stats: Optional[Stats]) -> Node:
    if stats is not None:
        stats.allocations += 1
    left_size = _size(left)
    sign = -1 if left_size & 1 else 1
    return Node(
        key=key,
        left=left,
        right=right,
        height=1 + max(_height(left), _height(right)),
        size=left_size + 1 + _size(right),
        alternating_sum=_alt(left) + sign * (key - _alt(right)),
        minimum=key if left is None else left.minimum,
        maximum=key if right is None else right.maximum,
    )


def _balance(key: int, left: Tree, right: Tree, stats: Optional[Stats]) -> Node:
    """Restore AVL balance when the child heights differ by at most two."""
    hl, hr = _height(left), _height(right)
    if hl > hr + 1:
        assert left is not None
        if _height(left.left) >= _height(left.right):
            return _make(
                left.key, left.left, _make(key, left.right, right, stats), stats
            )
        pivot = left.right
        assert pivot is not None
        return _make(
            pivot.key,
            _make(left.key, left.left, pivot.left, stats),
            _make(key, pivot.right, right, stats),
            stats,
        )
    if hr > hl + 1:
        assert right is not None
        if _height(right.right) >= _height(right.left):
            return _make(
                right.key, _make(key, left, right.left, stats), right.right, stats
            )
        pivot = right.left
        assert pivot is not None
        return _make(
            pivot.key,
            _make(key, left, pivot.left, stats),
            _make(right.key, pivot.right, right.right, stats),
            stats,
        )
    return _make(key, left, right, stats)


def join(left: Tree, key: int, right: Tree, stats: Optional[Stats] = None) -> Node:
    """Join ordered AVL trees with ``all(left) < key < all(right)``.

    Runs in O(1 + abs(height(left)-height(right))) time and new nodes.
    """
    if left is not None and left.maximum >= key:
        raise ValueError("left tree is not strictly below the joining key")
    if right is not None and right.minimum <= key:
        raise ValueError("right tree is not strictly above the joining key")
    if _height(left) > _height(right) + 1:
        assert left is not None
        _visit(stats)
        new_right = join(left.right, key, right, stats)
        return _balance(left.key, left.left, new_right, stats)
    if _height(right) > _height(left) + 1:
        assert right is not None
        _visit(stats)
        new_left = join(left, key, right.left, stats)
        return _balance(right.key, new_left, right.right, stats)
    return _make(key, left, right, stats)


def split(t: Tree, key: int, stats: Optional[Stats] = None) -> tuple[Tree, bool, Tree]:
    """Return (< key, whether key occurs, > key), persistently in O(log n)."""
    if t is None:
        return None, False, None
    _visit(stats)
    if key < t.minimum:
        return None, False, t
    if key > t.maximum:
        return t, False, None
    if key == t.key:
        return t.left, True, t.right
    if key < t.key:
        low, present, high = split(t.left, key, stats)
        return low, present, join(high, t.key, t.right, stats)
    low, present, high = split(t.right, key, stats)
    return join(t.left, t.key, low, stats), present, high


def _pop_min(t: Node, stats: Optional[Stats]) -> tuple[int, Tree]:
    _visit(stats)
    if t.left is None:
        return t.key, t.right
    key, new_left = _pop_min(t.left, stats)
    return key, _balance(t.key, new_left, t.right, stats)


def concat(left: Tree, right: Tree, stats: Optional[Stats] = None) -> Tree:
    """Catenate strictly separated ordered sets in O(log(n+2)) time."""
    if left is None:
        return right
    if right is None:
        return left
    if left.maximum >= right.minimum:
        raise ValueError("concatenated trees are not strictly separated")
    key, tail = _pop_min(right, stats)
    return join(left, key, tail, stats)


def insert(t: Tree, key: int, stats: Optional[Stats] = None) -> Node:
    """Insert one boundary; an existing key is an allocation-free no-op."""
    if t is None:
        return _make(key, None, None, stats)
    _visit(stats)
    if key == t.key:
        return t
    if key < t.key:
        left = insert(t.left, key, stats)
        return t if left is t.left else _balance(t.key, left, t.right, stats)
    right = insert(t.right, key, stats)
    return t if right is t.right else _balance(t.key, t.left, right, stats)


def delete(t: Tree, key: int, stats: Optional[Stats] = None) -> Tree:
    """Remove one boundary; a missing key is an allocation-free no-op."""
    if t is None:
        return None
    _visit(stats)
    if key < t.key:
        left = delete(t.left, key, stats)
        return t if left is t.left else _balance(t.key, left, t.right, stats)
    if key > t.key:
        right = delete(t.right, key, stats)
        return t if right is t.right else _balance(t.key, t.left, right, stats)
    if t.left is None:
        return t.right
    if t.right is None:
        return t.left
    replacement, right = _pop_min(t.right, stats)
    return _balance(replacement, t.left, right, stats)


def from_sorted(keys: Sequence[int], stats: Optional[Stats] = None) -> Tree:
    """Build an AVL set in linear time from strictly increasing integer keys."""
    if any(keys[i - 1] >= keys[i] for i in range(1, len(keys))):
        raise ValueError("keys must be strictly increasing")

    def build(lo: int, hi: int) -> Tree:
        if lo >= hi:
            return None
        mid = (lo + hi) // 2
        return _make(keys[mid], build(lo, mid), build(mid + 1, hi), stats)

    return build(0, len(keys))


def iter_keys(t: Tree, stats: Optional[Stats] = None) -> Iterator[int]:
    """In-order enumeration in O(number of keys + 1) time."""
    stack: list[Node] = []
    while t is not None or stack:
        while t is not None:
            _visit(stats)
            stack.append(t)
            t = t.left
        t = stack.pop()
        yield t.key
        t = t.right


def iter_between(
    t: Tree, lo: int, hi: int, stats: Optional[Stats] = None
) -> Iterator[int]:
    """Enumerate keys strictly between lo and hi in O(log(n+2)+output)."""
    if lo >= hi:
        return
    stack: list[Node] = []
    while t is not None:
        _visit(stats)
        if t.key <= lo:
            t = t.right
        else:
            stack.append(t)
            t = t.left
    while stack:
        t = stack.pop()
        if t.key >= hi:
            return
        yield t.key
        t = t.right
        while t is not None:
            _visit(stats)
            stack.append(t)
            t = t.left


def prefix_summary(
    t: Tree, end: int, stats: Optional[Stats] = None
) -> tuple[int, int]:
    """Return (count, alternating sum) for boundary keys strictly below end."""
    count, alternating = 0, 0
    while t is not None:
        _visit(stats)
        if end <= t.key:
            t = t.left
        else:
            left_size = _size(t.left)
            block_sum = _alt(t.left) + (-t.key if left_size & 1 else t.key)
            alternating += -block_sum if count & 1 else block_sum
            count += left_size + 1
            t = t.right
    return count, alternating


def from_sorted_boundaries(
    n: int,
    first: bool,
    boundaries: Sequence[int],
    stats: Optional[Stats] = None,
) -> Mask:
    return Mask(n, bool(first), from_sorted(boundaries, stats))


def from_bits(bits: Iterable[bool], stats: Optional[Stats] = None) -> Mask:
    """Reference constructor; scans an explicit bit vector once."""
    values = [bool(x) for x in bits]
    bounds = [i for i in range(1, len(values)) if values[i - 1] != values[i]]
    return from_sorted_boundaries(
        len(values), values[0] if values else False, bounds, stats
    )


def uniform(n: int, value: bool = False) -> Mask:
    return Mask(n, bool(value) if n else False, None)


def complement(mask: Mask) -> Mask:
    return Mask(mask.n, not mask.first if mask.n else False, mask.root)


def bit(mask: Mask, index: int, stats: Optional[Stats] = None) -> bool:
    if not 0 <= index < mask.n:
        raise IndexError("bit index out of range")
    if index == 0:
        return mask.first
    count, _ = prefix_summary(mask.root, index + 1, stats)
    return bool(mask.first ^ (count & 1))


def total_mass(mask: Mask) -> int:
    first = int(mask.first)
    return first * mask.n + (1 - 2 * first) * (
        (_size(mask.root) & 1) * mask.n - _alt(mask.root)
    )


def prefix_mass(mask: Mask, end: int, stats: Optional[Stats] = None) -> int:
    if not 0 <= end <= mask.n:
        raise IndexError("prefix endpoint out of range")
    if end == 0:
        return 0
    if end == mask.n:
        return total_mass(mask)
    count, alternating = prefix_summary(mask.root, end, stats)
    first = int(mask.first)
    return first * end + (1 - 2 * first) * ((count & 1) * end - alternating)


def mass(
    mask: Mask, start: int = 0, end: Optional[int] = None, stats: Optional[Stats] = None
) -> int:
    if end is None:
        end = mask.n
    if not 0 <= start <= end <= mask.n:
        raise IndexError("range endpoints out of order or out of range")
    return prefix_mass(mask, end, stats) - prefix_mass(mask, start, stats)


def select_one(mask: Mask, rank: int, stats: Optional[Stats] = None) -> int:
    """Return the position of the zero-based rank-th one, in O(log(b+2))."""
    if not 0 <= rank < total_mass(mask):
        raise IndexError("one rank out of range")
    t, lo, hi, incoming = mask.root, 0, mask.n, int(mask.first)
    while t is not None:
        _visit(stats)
        left_parity = _size(t.left) & 1
        left_mass = incoming * (t.key - lo) + (1 - 2 * incoming) * (
            left_parity * t.key - _alt(t.left)
        )
        if rank < left_mass:
            hi = t.key
            t = t.left
        else:
            rank -= left_mass
            incoming ^= left_parity ^ 1
            lo = t.key
            t = t.right
    assert incoming == 1 and 0 <= rank < hi - lo
    return lo + rank


def run_count(mask: Mask) -> int:
    """Number of maximal nonempty one-runs, in constant time."""
    if not mask.n:
        return 0
    return (_size(mask.root) + int(mask.first) + 1) // 2


def select_boundary(t: Tree, rank: int, stats: Optional[Stats] = None) -> int:
    """Select the zero-based rank-th boundary key in O(log(b+2)) time."""
    if not 0 <= rank < _size(t):
        raise IndexError("boundary rank out of range")
    while t is not None:
        _visit(stats)
        left_size = _size(t.left)
        if rank < left_size:
            t = t.left
        elif rank == left_size:
            return t.key
        else:
            rank -= left_size + 1
            t = t.right
    raise AssertionError("unreachable: invalid stored subtree size")


def select_run(mask: Mask, rank: int, stats: Optional[Stats] = None) -> tuple[int, int]:
    """Return endpoints of the zero-based rank-th maximal one-run."""
    if not 0 <= rank < run_count(mask):
        raise IndexError("one-run rank out of range")
    if mask.first:
        start = 0 if rank == 0 else select_boundary(mask.root, 2 * rank - 1, stats)
        end_rank = 2 * rank
    else:
        start = select_boundary(mask.root, 2 * rank, stats)
        end_rank = 2 * rank + 1
    end = (
        select_boundary(mask.root, end_rank, stats)
        if end_rank < _size(mask.root)
        else mask.n
    )
    return start, end


def iter_runs(
    mask: Mask,
    start: int = 0,
    end: Optional[int] = None,
    stats: Optional[Stats] = None,
) -> Iterator[tuple[int, int]]:
    """Enumerate maximal one-runs clipped to [start,end), in coordinate order.

    The whole-mask path is O(r+1), with no initial logarithmic search.
    A proper subrange takes O(log(b+2)+r), where b is the mask boundary count.
    """
    if end is None:
        end = mask.n
    if not 0 <= start <= end <= mask.n:
        raise IndexError("range endpoints out of order or out of range")
    if start == end:
        return
    incoming = mask.first if start == 0 else bit(mask, start, stats)
    opened = start if incoming else None
    boundaries = (
        iter_keys(mask.root, stats)
        if start == 0 and end == mask.n
        else iter_between(mask.root, start, end, stats)
    )
    for boundary in boundaries:
        if incoming:
            assert opened is not None
            yield opened, boundary
            opened = None
        else:
            opened = boundary
        incoming = not incoming
    if incoming:
        assert opened is not None
        yield opened, end


def splice(
    target: Mask,
    source: Mask,
    start: int,
    end: int,
    stats: Optional[Stats] = None,
) -> Mask:
    """Persistently copy source[start:end] into target at the same coordinates.

    Internal source boundaries are reused as a sliced subtree.  Only the two
    splice endpoints need recomputing; the number of source boundaries copied
    has no effect on the asymptotic update cost.
    """
    if target.n != source.n:
        raise ValueError("aligned masks must have the same length")
    n = target.n
    if not 0 <= start <= end <= n:
        raise IndexError("splice endpoints out of order or out of range")
    if start == end or target is source:
        return target
    if start == 0 and end == n:
        return source

    left_change = start > 0 and (
        bit(target, start - 1, stats) != bit(source, start, stats)
    )
    right_change = end < n and (
        bit(source, end - 1, stats) != bit(target, end, stats)
    )
    first = source.first if start == 0 else target.first

    left, _, after_left = split(target.root, start, stats)
    _, _, right = split(after_left, end, stats)
    _, _, source_tail = split(source.root, start, stats)
    middle, _, _ = split(source_tail, end, stats)

    merged = join(left, start, middle, stats) if left_change else concat(left, middle, stats)
    merged = join(merged, end, right, stats) if right_change else concat(merged, right, stats)
    return Mask(n, first, merged)


def validate_tree(t: Tree) -> None:
    """Expensive debug check; not used by the data-structure operations."""
    def check(node: Tree) -> tuple[int, int, int, Optional[int], Optional[int]]:
        if node is None:
            return 0, 0, 0, None, None
        hl, nl, al, low_l, high_l = check(node.left)
        hr, nr, ar, low_r, high_r = check(node.right)
        assert high_l is None or high_l < node.key
        assert low_r is None or node.key < low_r
        assert abs(hl - hr) <= 1
        assert node.height == 1 + max(hl, hr)
        assert node.size == nl + nr + 1
        expected_alt = al + (-1 if nl & 1 else 1) * (node.key - ar)
        assert node.alternating_sum == expected_alt
        expected_min = node.key if low_l is None else low_l
        expected_max = node.key if high_r is None else high_r
        assert node.minimum == expected_min
        assert node.maximum == expected_max
        return node.height, node.size, expected_alt, expected_min, expected_max

    check(t)


def validate_mask(mask: Mask) -> None:
    validate_tree(mask.root)
    assert mask.n >= 0
    if mask.n == 0:
        assert not mask.first and mask.root is None
    elif mask.root is not None:
        assert 1 <= mask.root.minimum <= mask.root.maximum < mask.n
    assert 0 <= total_mass(mask) <= mask.n

