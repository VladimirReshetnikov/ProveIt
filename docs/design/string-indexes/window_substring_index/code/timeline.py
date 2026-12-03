"""Exact suffix-class labels and text-order predecessors at every length.

Text positions and suffix-array ranks are zero based. Substring lengths are
positive and both length endpoints in a record are inclusive.
A suffix shorter than the current length has a private singleton class.
Empty input has no positive lengths and produces an empty timeline.
"""

from __future__ import annotations

from typing import NamedTuple


class TimelineRecord(NamedTuple):
    position: int
    lo: int
    hi: int
    label: int
    prev: int


def suffix_array(text: str) -> list[int]:
    """Return starting positions in lexicographic suffix order.

    Prefix doubling and comparison sorting take O(n log^2 n) time.
    The virtual end-of-string symbol precedes every Python character.
    """
    n = len(text)
    order = list(range(n))
    rank = [ord(character) for character in text]
    width = 1
    while width < n:
        keys = [(rank[i], rank[i + width] if i + width < n else -1)
                for i in range(n)]
        order.sort(key=keys.__getitem__)
        new_rank = [0] * n
        for left, right in zip(order, order[1:]):
            new_rank[right] = new_rank[left] + (keys[right] != keys[left])
        rank = new_rank
        if rank[order[-1]] == n - 1:
            break
        width *= 2
    return order


def suffix_array_lcp(text: str) -> tuple[list[int], list[int]]:
    """Return (suffix array, adjacent LCPs); lcp[r] compares sa[r:r+2].

    The LCP construction is Kasai's algorithm. The empty and single-character
    cases both return an empty LCP list.
    """
    order = suffix_array(text)
    n = len(order)
    rank = [0] * n
    for r, pos in enumerate(order):
        rank[pos] = r
    lcp = [0] * max(0, n - 1)
    common = 0
    for pos in range(n):
        r = rank[pos]
        if r == n - 1:
            common = 0
            continue
        other = order[r + 1]
        while (pos + common < n and other + common < n
               and text[pos + common] == text[other + common]):
            common += 1
        lcp[r] = common
        common = max(0, common - 1)
    return order, lcp


class _PositionTree:
    """Sparse segment tree on text positions with occupied extrema."""
    __slots__ = ("first", "last", "left", "right")

    def __init__(self, position: int) -> None:
        self.first = self.last = position
        self.left: _PositionTree | None = None
        self.right: _PositionTree | None = None


def _singleton(pos: int, start: int, stop: int) -> _PositionTree:
    node = _PositionTree(pos)
    if stop - start > 1:
        middle = (start + stop) // 2
        if pos < middle:
            node.left = _singleton(pos, start, middle)
        else:
            node.right = _singleton(pos, middle, stop)
    return node


def _meld(a: _PositionTree | None,
          b: _PositionTree | None) -> _PositionTree | None:
    """Meld disjoint position sets built on the same coordinate intervals."""
    if a is None:
        return b
    if b is None:
        return a
    a.left = _meld(a.left, b.left)
    a.right = _meld(a.right, b.right)
    a.first = min(a.first, b.first)
    a.last = max(a.last, b.last)
    return a


def _successor(node: _PositionTree, pos: int) -> int:
    while node.first <= pos:
        if node.last <= pos:
            return -1
        if node.left is not None and node.left.last > pos:
            node = node.left
        else:
            assert node.right is not None
            node = node.right
    return node.first


def _predecessor(node: _PositionTree, pos: int) -> int:
    while node.last >= pos:
        if node.first >= pos:
            return -1
        if node.right is not None and node.right.first < pos:
            node = node.right
        else:
            assert node.left is not None
            node = node.left
    return node.last


def build_timeline(text: str) -> list[TimelineRecord]:
    """Return the maximal constant (class label, predecessor) intervals.

    Two valid starts have the same label exactly when their length-k strings
    are equal. The predecessor is the previous member of this class in text
    order, or -1. Records are sorted by (position, lo). Class labels are
    suffix positions, chosen by union by size with left-edge ties retained.

    For a merge, all members of the transferred class are revisited. In the
    retained class only the old successors of transferred positions can gain
    a predecessor. Recomputing these values after melding both complete
    classes handles all changes even when transferred positions are adjacent.

    O(n log^2(n+1)) time and O(n log(n+1)) space including the output.
    """
    n = len(text)
    if not n:
        return []
    order, lcp = suffix_array_lcp(text)
    edges = sorted(((length, rank) for rank, length in enumerate(lcp) if length),
                   key=lambda item: (-item[0], item[1]))
    member = [[pos] for pos in range(n)]
    trees = [_singleton(pos, 0, n) for pos in range(n)]
    label = list(range(n))
    prev = [-1] * n
    high = [n] * n
    seen = [-1] * n
    result = []
    for event, (length, rank) in enumerate(edges):
        keep, move = label[order[rank]], label[order[rank + 1]]
        if keep == move:
            continue
        if len(member[keep]) < len(member[move]):
            keep, move = move, keep
        changed = list(member[move])
        for pos in member[move]:
            after = _successor(trees[keep], pos)
            if after >= 0 and seen[after] != event:
                changed.append(after)
                seen[after] = event
        merged = _meld(trees[keep], trees[move])
        assert merged is not None
        trees[keep] = merged
        for pos in changed:
            before = _predecessor(merged, pos)
            if label[pos] == keep and prev[pos] == before:
                continue
            # Consecutive unions at one length have no intermediate query.
            if length < high[pos]:
                result.append(TimelineRecord(pos, length + 1, high[pos],
                                             label[pos], prev[pos]))
            label[pos], prev[pos], high[pos] = keep, before, length
        member[keep].extend(member[move])
        member[move].clear()
    for pos in range(n):
        result.append(TimelineRecord(pos, 1, high[pos], label[pos], prev[pos]))
    result.sort()
    return result
