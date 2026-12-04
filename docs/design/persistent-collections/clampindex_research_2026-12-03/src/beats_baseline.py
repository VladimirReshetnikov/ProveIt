"""Persistent, extrema-based chmin/sum baseline for the paper's replay test.

This is a direct path-copy version of the max/strict-second-max rule described
by Ruyi Ji (2017), https://codeforces.com/blog/entry/57319 .  It additionally
recognizes whole-subtree assignment when cap <= minimum.  It is intentionally
an explicit algorithmic baseline, not a model of every possible beats variant.
No code was copied from the cited source.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Optional


@dataclass
class Work:
    visits: int = 0
    allocations: int = 0


@dataclass(frozen=True, slots=True)
class Node:
    size: int
    total: int
    minimum: int
    maximum: int
    second: Optional[int]
    maxima: int
    left: Optional[Node] = None
    right: Optional[Node] = None


def _join(left: Node, right: Node, work: Work) -> Node:
    work.allocations += 1
    maximum = max(left.maximum, right.maximum)
    below = [x for x in (left.maximum, left.second, right.maximum, right.second)
             if x is not None and x < maximum]
    return Node(left.size + right.size, left.total + right.total,
                min(left.minimum, right.minimum), maximum,
                max(below) if below else None,
                (left.maxima if left.maximum == maximum else 0) +
                (right.maxima if right.maximum == maximum else 0), left, right)


def build(values: list[int]) -> Optional[Node]:
    def rec(lo: int, hi: int) -> Node:
        if hi - lo == 1:
            x = values[lo]
            return Node(1, x, x, x, None, 1)
        mid = (lo + hi) // 2
        return _join(rec(lo, mid), rec(mid, hi), work)
    work = Work()
    return rec(0, len(values)) if values else None


def cap(node: Optional[Node], ceiling: int, work: Work) -> Optional[Node]:
    if node is None:
        return None
    work.visits += 1
    if node.maximum <= ceiling:
        return node
    if ceiling <= node.minimum:
        work.allocations += 1
        return Node(node.size, ceiling * node.size, ceiling, ceiling, None,
                    node.size, node.left, node.right)
    if node.second is None or node.second < ceiling:
        work.allocations += 1
        return Node(node.size, node.total -
                    (node.maximum - ceiling) * node.maxima,
                    min(node.minimum, ceiling), ceiling, node.second,
                    node.maxima, node.left, node.right)
    assert node.left is not None and node.right is not None
    # Push the old cap before applying a newer cap.  All returned nodes are new
    # or already shared immutable nodes; the parent snapshot is never changed.
    left = (cap(node.left, node.maximum, work)
            if node.left.maximum > node.maximum else node.left)
    right = (cap(node.right, node.maximum, work)
             if node.right.maximum > node.maximum else node.right)
    left = cap(left, ceiling, work)
    right = cap(right, ceiling, work)
    assert left is not None and right is not None
    return _join(left, right, work)


def values(node: Optional[Node]) -> list[int]:
    def rec(current: Node, inherited: Optional[int]) -> list[int]:
        bound = current.maximum if inherited is None else min(inherited, current.maximum)
        if current.left is None:
            return [min(current.maximum, bound)]
        assert current.right is not None
        return rec(current.left, bound) + rec(current.right, bound)
    return rec(node, None) if node else []
