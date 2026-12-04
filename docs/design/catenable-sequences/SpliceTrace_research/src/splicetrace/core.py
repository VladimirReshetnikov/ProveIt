"""SpliceTrace: immutable signed-run ropes and branching edit histories.

The rope is an AVL tree balanced by the number of leaves, not by the number
of represented records. A leaf can represent an arbitrarily long consecutive
range of original record ranks. Every node caches its represented length and
AVL height; an internal reversal flag denotes a reversed view of the entire
subtree. No operation mutates a retained node.

The central invariant is that each version is a permutation of range(n).
Consequently its nonempty leaves number at most n, even without coalescing.
The history-relative compiler starts afresh from one identity run and replays
only the edits on the path between the two queried versions. A reversal cuts
at most two leaves and an adjacent-block transposition at most three, so the
compiler has at most 1 + 3*k leaves after k path edges (for n > 0).

All public positions are zero-based and all ranges are half-open. Transpose
exchanges the adjacent blocks [l, m) and [m, r), keeping each block's order.
Counters are optional diagnostic observations; they never affect algorithms.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterable, Iterator, Literal, Optional


_COUNTERS = {"nodes_created": 0, "join_calls": 0, "split_calls": 0}


def reset_counters() -> None:
    """Reset process-local diagnostic counters (not thread-local)."""
    for key in _COUNTERS:
        _COUNTERS[key] = 0


def counters() -> dict[str, int]:
    """Return a copy of process-local diagnostic counters."""
    return dict(_COUNTERS)


@dataclass(frozen=True, slots=True)
class Run:
    """The nonempty sequence start + step*t, 0 <= t < length."""

    start: int
    length: int
    step: int = 1

    def __post_init__(self) -> None:
        if self.length <= 0:
            raise ValueError("run length must be positive")
        if self.step not in (-1, 1):
            raise ValueError("run step must be +1 or -1")

    @property
    def low(self) -> int:
        """Inclusive lower endpoint of the represented rank interval."""
        return min(self.start, self.start + self.step * (self.length - 1))

    @property
    def high(self) -> int:
        """Exclusive upper endpoint of the represented rank interval."""
        return max(self.start, self.start + self.step * (self.length - 1)) + 1

    def reversed(self) -> Run:
        return Run(self.start + self.step * (self.length - 1), self.length, -self.step)


@dataclass(frozen=True, slots=True, eq=False)
class Node:
    """An immutable AVL leaf or internal node; use public rope operations."""

    size: int
    height: int
    run: Optional[Run] = None
    left: Optional[Node] = field(default=None, repr=False)
    right: Optional[Node] = field(default=None, repr=False)
    rev: bool = False


Root = Optional[Node]


def _new(size: int, height: int, run: Optional[Run] = None,
         left: Root = None, right: Root = None, rev: bool = False) -> Node:
    _COUNTERS["nodes_created"] += 1
    return Node(size, height, run, left, right, rev)


def _leaf(run: Run) -> Node:
    return _new(run.length, 1, run=run)


def length(root: Root) -> int:
    """Number of represented records, in constant time."""
    return 0 if root is None else root.size


def _height(root: Root) -> int:
    return 0 if root is None else root.height


def _node(left: Node, right: Node) -> Node:
    return _new(left.size + right.size, 1 + max(left.height, right.height),
                left=left, right=right)


def _flip(root: Root) -> Root:
    if root is None or root.size <= 1:
        return root
    if root.run is not None:
        return _leaf(root.run.reversed())
    return _new(root.size, root.height, left=root.left, right=root.right,
                rev=not root.rev)


def _push(root: Node) -> Node:
    """Expose logical children using only a constant number of new nodes."""
    if not root.rev:
        return root
    assert root.run is None and root.left is not None and root.right is not None
    left = _flip(root.right)
    right = _flip(root.left)
    assert left is not None and right is not None
    return _node(left, right)


def _balance(left: Node, right: Node) -> Node:
    """Join children whose heights differ by at most two, with AVL rotation."""
    if left.height > right.height + 1:
        left = _push(left)
        assert left.left is not None and left.right is not None
        if left.left.height >= left.right.height:
            return _node(left.left, _node(left.right, right))
        middle = _push(left.right)
        assert middle.left is not None and middle.right is not None
        return _node(_node(left.left, middle.left), _node(middle.right, right))
    if right.height > left.height + 1:
        right = _push(right)
        assert right.left is not None and right.right is not None
        if right.right.height >= right.left.height:
            return _node(_node(left, right.left), right.right)
        middle = _push(right.left)
        assert middle.left is not None and middle.right is not None
        return _node(_node(left, middle.left), _node(middle.right, right.right))
    return _node(left, right)


def _join(left: Root, right: Root) -> Root:
    """Persistent AVL concatenation in O(1 + abs(height difference))."""
    _COUNTERS["join_calls"] += 1
    if left is None:
        return right
    if right is None:
        return left
    if left.height > right.height + 1:
        left = _push(left)
        assert left.left is not None and left.right is not None
        joined = _join(left.right, right)
        assert joined is not None
        return _balance(left.left, joined)
    if right.height > left.height + 1:
        right = _push(right)
        assert right.left is not None and right.right is not None
        joined = _join(left, right.left)
        assert joined is not None
        return _balance(joined, right.right)
    return _node(left, right)


def _split(root: Root, position: int) -> tuple[Root, Root]:
    """Persistent split; caller guarantees 0 <= position <= length(root)."""
    _COUNTERS["split_calls"] += 1
    if root is None:
        return None, None
    if position == 0:
        return None, root
    if position == root.size:
        return root, None
    if root.run is not None:
        run = root.run
        return (_leaf(Run(run.start, position, run.step)),
                _leaf(Run(run.start + run.step * position,
                          run.length - position, run.step)))
    root = _push(root)
    assert root.left is not None and root.right is not None
    left_size = root.left.size
    if position < left_size:
        before, after = _split(root.left, position)
        return before, _join(after, root.right)
    if position == left_size:
        return root.left, root.right
    before, after = _split(root.right, position - left_size)
    return _join(root.left, before), after


def identity(n: int) -> Root:
    """Represent range(n) in one leaf, or None for n == 0."""
    if n < 0:
        raise ValueError("length must be nonnegative")
    return None if n == 0 else _leaf(Run(0, n))


def reverse(root: Root, l: int, r: int) -> Root:
    """Reverse [l, r), retaining every earlier root unchanged."""
    if not 0 <= l <= r <= length(root):
        raise ValueError("reverse requires 0 <= l <= r <= length")
    if r - l <= 1:
        return root
    if l == 0 and r == length(root):
        return _flip(root)
    before, rest = _split(root, l)
    middle, after = _split(rest, r - l)
    return _join(_join(before, _flip(middle)), after)


def transpose(root: Root, l: int, m: int, r: int) -> Root:
    """Exchange [l, m) and [m, r) without changing order inside either."""
    if not 0 <= l <= m <= r <= length(root):
        raise ValueError("transpose requires 0 <= l <= m <= r <= length")
    if l == m or m == r:
        return root
    before, rest = _split(root, l)
    first, rest = _split(rest, m - l)
    second, after = _split(rest, r - m)
    return _join(_join(_join(before, second), first), after)


def at(root: Root, position: int) -> int:
    """Return the original record rank at a current position."""
    if not 0 <= position < length(root):
        raise IndexError("rope position out of range")
    assert root is not None
    while True:
        if root.rev:
            position = root.size - 1 - position
        if root.run is not None:
            return root.run.start + root.run.step * position
        assert root.left is not None and root.right is not None
        if position < root.left.size:
            root = root.left
        else:
            position -= root.left.size
            root = root.right


def iter_runs(root: Root) -> Iterator[Run]:
    """Yield nonempty signed leaves in logical order, without mutating nodes."""
    if root is None:
        return
    stack: list[tuple[Node, bool]] = [(root, False)]
    while stack:
        node, inherited_reverse = stack.pop()
        backwards = inherited_reverse ^ node.rev
        if node.run is not None:
            yield node.run.reversed() if backwards else node.run
        else:
            assert node.left is not None and node.right is not None
            if backwards:
                stack.append((node.left, True))
                stack.append((node.right, True))
            else:
                stack.append((node.right, False))
                stack.append((node.left, False))


def coalesce_runs(runs: Iterable[Run]) -> Iterator[Run]:
    """Safely combine neighboring runs with equal step and adjacent values.

    This optional linear pass does not reinterpret signs on singleton runs;
    no minimality claim is made for the returned representation.
    """
    pending: Optional[Run] = None
    for run in runs:
        if (pending is not None and pending.step == run.step
                and pending.start + pending.step * pending.length == run.start):
            pending = Run(pending.start, pending.length + run.length, pending.step)
        else:
            if pending is not None:
                yield pending
            pending = run
    if pending is not None:
        yield pending


@dataclass(frozen=True, slots=True)
class Edit:
    """One reversible positional edit. Use keywords for the optional m field."""

    kind: Literal["reverse", "transpose"]
    l: int
    r: int
    m: Optional[int] = None

    def __post_init__(self) -> None:
        if self.kind not in ("reverse", "transpose"):
            raise ValueError("unsupported edit kind")
        if self.kind == "reverse":
            if self.m is not None or not 0 <= self.l <= self.r:
                raise ValueError("invalid reversal edit")
        elif self.m is None or not 0 <= self.l <= self.m <= self.r:
            raise ValueError("invalid transposition edit")

    def inverse(self) -> Edit:
        if self.kind == "reverse":
            return self
        assert self.m is not None
        return Edit("transpose", self.l, self.r, self.l + self.r - self.m)

    def apply(self, root: Root) -> Root:
        if self.kind == "reverse":
            return reverse(root, self.l, self.r)
        assert self.m is not None
        return transpose(root, self.l, self.m, self.r)


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    """One retained root in a branching history; equality is object identity."""

    root: Root = field(repr=False)
    parent: Optional[Version] = field(repr=False)
    depth: int
    edit: Optional[Edit]
    history: History = field(repr=False)

    @property
    def n(self) -> int:
        return self.history.n


class History:
    """Fully persistent permutations of one fixed universe of n unique IDs.

    Calling an edit on any retained Version creates a child of that version.
    There is no global current version. Forking is simply retaining a handle;
    operations that provably do nothing return the original handle.
    """

    __slots__ = ("n", "root")

    def __init__(self, n: int) -> None:
        self.n = n
        self.root = Version(identity(n), None, 0, None, self)

    def _apply(self, version: Version, edit: Edit) -> Version:
        if version.history is not self:
            raise ValueError("version belongs to a different history")
        root = edit.apply(version.root)
        if root is version.root:
            return version
        return Version(root, version, version.depth + 1, edit, self)

    def reverse(self, version: Version, l: int, r: int) -> Version:
        return self._apply(version, Edit("reverse", l, r))

    def transpose(self, version: Version, l: int, m: int, r: int) -> Version:
        return self._apply(version, Edit("transpose", l, r, m))


def path_edits(a: Version, b: Version) -> tuple[list[Edit], int]:
    """Return the edit script a -> b and its edge count in O(k) time.

    Depth-guided parent traversal both discovers the common ancestor and
    emits the required path. It needs no binary-lifting table, no global
    version count, and no logarithm of the total retained history size.
    """
    if a.history is not b.history:
        raise ValueError("versions must belong to the same history")
    ascent: list[Edit] = []
    descent: list[Edit] = []
    x, y = a, b
    while x.depth > y.depth:
        assert x.edit is not None and x.parent is not None
        ascent.append(x.edit.inverse())
        x = x.parent
    while y.depth > x.depth:
        assert y.edit is not None and y.parent is not None
        descent.append(y.edit)
        y = y.parent
    while x is not y:
        assert x.edit is not None and x.parent is not None
        assert y.edit is not None and y.parent is not None
        ascent.append(x.edit.inverse())
        descent.append(y.edit)
        x, y = x.parent, y.parent
    ascent.extend(reversed(descent))
    return ascent, len(ascent)


@dataclass(frozen=True, slots=True)
class BridgeData:
    """B-order signed intervals whose values are positions in version A."""

    runs: tuple[Run, ...]
    n: int
    history_edges: int


def compile_bridge(a: Version, b: Version) -> BridgeData:
    """Compile positions in A, listed in B order, without reading n records.

    Worst-case time is O((k+1) log(k+2)) and auxiliary space O(k+1), with
    unit-cost arithmetic on O(log(n+history_size))-bit words. The actual
    version ropes and all other branches are untouched. The returned run
    list contains at most min(n, 1+3*k) entries when n > 0, and none at n=0.
    """
    edits, count = path_edits(a, b)
    root = identity(a.n)
    for edit in edits:
        root = edit.apply(root)
    return BridgeData(tuple(coalesce_runs(iter_runs(root))), a.n, count)

