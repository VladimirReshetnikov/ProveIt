"""Immutable aligned-copy value tree for BoundaryPatch.

Coordinates are supplied by the caller. BASE therefore denotes the same
immutable baseline at every canonical interval; a constant descriptor can
also be shared at different depths. Only Mixed nodes depend on that interval.
All costs exclude separately reclaiming unreachable retained histories.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Iterator, Sequence, Union


@dataclass(frozen=True, slots=True)
class Base:
    pass


BASE = Base()


@dataclass(frozen=True, slots=True)
class Constant:
    value: int


@dataclass(frozen=True, slots=True, eq=False)
class Mixed:
    left: ValueNode
    right: ValueNode


ValueNode = Union[Base, Constant, Mixed]


@dataclass(slots=True)
class Counters:
    visits: int = 0
    allocations: int = 0


COUNTERS = Counters()


def reset_counters() -> None:
    COUNTERS.visits = COUNTERS.allocations = 0


def counters() -> dict[str, int]:
    return {"visits": COUNTERS.visits, "allocations": COUNTERS.allocations}


def _children(node: ValueNode) -> tuple[ValueNode, ValueNode]:
    if isinstance(node, Mixed):
        return node.left, node.right
    return node, node


def _combine(left: ValueNode, right: ValueNode) -> ValueNode:
    if left is BASE and right is BASE:
        return BASE
    if isinstance(left, Constant) and isinstance(right, Constant):
        if left.value == right.value:
            return left
    COUNTERS.allocations += 1
    return Mixed(left, right)


def replace(dst: ValueNode, src: ValueNode, n: int,
            start: int, stop: int) -> ValueNode:
    """Replace dst[start:stop] by the SAME coordinates of src, in O(log n).

    Fully covered source nodes are reused; at most two recursion paths are
    partial at each depth. Neither input is modified.
    """
    if not 0 <= start <= stop <= n:
        raise IndexError("invalid replacement interval")
    if start == stop or dst is src:
        return dst

    def visit(old: ValueNode, source: ValueNode, lo: int, hi: int) -> ValueNode:
        COUNTERS.visits += 1
        if stop <= lo or hi <= start or old is source:
            return old
        if start <= lo and hi <= stop:
            return source
        middle = (lo + hi) // 2
        dl, dr = _children(old)
        sl, sr = _children(source)
        left = visit(dl, sl, lo, middle)
        right = visit(dr, sr, middle, hi)
        if isinstance(old, Mixed) and left is old.left and right is old.right:
            return old
        return _combine(left, right)

    return visit(dst, src, 0, n)


def at(root: ValueNode, baseline: Sequence[int], index: int) -> int:
    n = len(baseline)
    if not 0 <= index < n:
        raise IndexError("value index out of range")
    lo, hi, node = 0, n, root
    while True:
        COUNTERS.visits += 1
        if node is BASE:
            return baseline[index]
        if isinstance(node, Constant):
            return node.value
        middle = (lo + hi) // 2
        if index < middle:
            node, hi = node.left, middle
        else:
            node, lo = node.right, middle


def values(root: ValueNode, baseline: Sequence[int]) -> Iterator[int]:
    """Materialize in O(n); diagnostic/output operation, never used by edits."""
    # An explicit stack keeps each emitted scalar at one generator level.
    # Recursive yield-from at each ancestor would add height-many delegation
    # steps per scalar in a fully fragmented payload tree.
    stack = [(root, 0, len(baseline))]
    while stack:
        node, lo, hi = stack.pop()
        if lo == hi:
            continue
        if node is BASE:
            for i in range(lo, hi):
                yield baseline[i]
        elif isinstance(node, Constant):
            for _ in range(lo, hi):
                yield node.value
        else:
            middle = (lo + hi) // 2
            stack.append((node.right, middle, hi))
            stack.append((node.left, lo, middle))


def validate(root: ValueNode, n: int) -> int:
    """Check canonical interval structure; return Mixed node occurrences."""
    def walk(node: ValueNode, lo: int, hi: int) -> int:
        if not isinstance(node, Mixed):
            assert node is BASE or isinstance(node, Constant)
            return 0
        assert hi - lo >= 2
        middle = (lo + hi) // 2
        assert not (node.left is BASE and node.right is BASE)
        if isinstance(node.left, Constant) and isinstance(node.right, Constant):
            assert node.left.value != node.right.value
        return 1 + walk(node.left, lo, middle) + walk(node.right, middle, hi)
    return walk(root, 0, n)
