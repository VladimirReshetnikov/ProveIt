"""Baseline Standard Persistent Rope (chunked AVL rope without content-defined
chunking or polynomial fingerprints, matching standard TextRope designs).

Supports:
  - char_at / insert / delete / split / concat: O(log n)
  - equals / substring_equals / lcp / compare / first_diff / is_palindrome / diff:
    Theta(n) (or Theta(len)) linear scan
"""

from __future__ import annotations

from typing import Iterator, List, Optional, Tuple


class _RNode:
    __slots__ = ("text", "left", "right", "length", "height")

    def __init__(
        self,
        text: Optional[str],
        left: Optional[_RNode],
        right: Optional[_RNode],
        length: int,
        height: int,
    ) -> None:
        self.text = text
        self.left = left
        self.right = right
        self.length = length
        self.height = height


def _h(n: Optional[_RNode]) -> int:
    return 0 if n is None else n.height


def _ln(n: Optional[_RNode]) -> int:
    return 0 if n is None else n.length


def _mk_leaf(s: str) -> _RNode:
    return _RNode(s, None, None, len(s), 1)


def _mk_int(l: _RNode, r: _RNode) -> _RNode:
    hl, hr = l.height, r.height
    return _RNode(None, l, r, l.length + r.length, (hl if hl > hr else hr) + 1)


def _concat(l: Optional[_RNode], r: Optional[_RNode]) -> Optional[_RNode]:
    if l is None:
        return r
    if r is None:
        return l
    hl, hr = l.height, r.height
    if abs(hl - hr) <= 1:
        return _mk_int(l, r)
    if hl > hr + 1:
        assert l.left is not None and l.right is not None
        nr = _concat(l.right, r)
        assert nr is not None
        if _h(nr) <= _h(l.left) + 1:
            return _mk_int(l.left, nr)
        assert nr.left is not None and nr.right is not None
        return _mk_int(_mk_int(l.left, nr.left), nr.right)
    assert r.left is not None and r.right is not None
    nl = _concat(l, r.left)
    assert nl is not None
    if _h(nl) <= _h(r.right) + 1:
        return _mk_int(nl, r.right)
    assert nl.left is not None and nl.right is not None
    return _mk_int(nl.left, _mk_int(nl.right, r.right))


def _split(n: Optional[_RNode], idx: int) -> Tuple[Optional[_RNode], Optional[_RNode]]:
    if n is None or idx <= 0:
        return None, n
    if idx >= n.length:
        return n, None
    if n.text is not None:
        return _mk_leaf(n.text[:idx]), _mk_leaf(n.text[idx:])
    assert n.left is not None and n.right is not None
    ll = n.left.length
    if idx == ll:
        return n.left, n.right
    if idx < ll:
        a, b = _split(n.left, idx)
        return a, _concat(b, n.right)
    a, b = _split(n.right, idx - ll)
    return _concat(n.left, a), b


def _iter_chars(n: Optional[_RNode]) -> Iterator[str]:
    if n is None:
        return
    if n.text is not None:
        yield from n.text
        return
    yield from _iter_chars(n.left)
    yield from _iter_chars(n.right)


class StandardPersistentRopeBaseline:
    """Standard persistent AVL rope baseline (no fingerprints, no CDC)."""

    __slots__ = ("_root",)

    def __init__(self, root: Optional[_RNode] = None) -> None:
        self._root = root

    @classmethod
    def from_str(cls, s: str, chunk: int = 32) -> StandardPersistentRopeBaseline:
        if not s:
            return cls(None)
        leaves = [_mk_leaf(s[i:i + chunk]) for i in range(0, len(s), chunk)]
        def build(lo: int, hi: int) -> _RNode:
            if hi - lo == 1:
                return leaves[lo]
            mid = (lo + hi) // 2
            return _mk_int(build(lo, mid), build(mid, hi))
        return cls(build(0, len(leaves)))

    def __len__(self) -> int:
        return _ln(self._root)

    def char_at(self, idx: int) -> str:
        n = self._root
        while n is not None:
            if n.text is not None:
                return n.text[idx]
            assert n.left is not None and n.right is not None
            if idx < n.left.length:
                n = n.left
            else:
                idx -= n.left.length
                n = n.right
        raise IndexError("out of bounds")

    def concat(self, other: StandardPersistentRopeBaseline) -> StandardPersistentRopeBaseline:
        return StandardPersistentRopeBaseline(_concat(self._root, other._root))

    def split(self, idx: int) -> Tuple[StandardPersistentRopeBaseline, StandardPersistentRopeBaseline]:
        l, r = _split(self._root, idx)
        return StandardPersistentRopeBaseline(l), StandardPersistentRopeBaseline(r)

    def insert(self, idx: int, s: str) -> StandardPersistentRopeBaseline:
        l, r = self.split(idx)
        return l.concat(StandardPersistentRopeBaseline.from_str(s)).concat(r)

    def delete(self, start: int, stop: int) -> StandardPersistentRopeBaseline:
        l, rest = self.split(start)
        _, r = rest.split(stop - start)
        return l.concat(r)

    def to_str(self) -> str:
        return "".join(_iter_chars(self._root))

    def equals(self, other: StandardPersistentRopeBaseline) -> bool:
        if len(self) != len(other):
            return False
        for a, b in zip(_iter_chars(self._root), _iter_chars(other._root)):
            if a != b:
                return False
        return True

    def compare(self, other: StandardPersistentRopeBaseline) -> int:
        for a, b in zip(_iter_chars(self._root), _iter_chars(other._root)):
            if a != b:
                return -1 if a < b else 1
        if len(self) < len(other):
            return -1
        if len(self) > len(other):
            return 1
        return 0

    def substring_equals(self, l1: int, other: StandardPersistentRopeBaseline, l2: int, length: int) -> bool:
        s1 = self.split(l1)[1].split(length)[0].to_str()
        s2 = other.split(l2)[1].split(length)[0].to_str()
        return s1 == s2

    def is_palindrome(self, start: int, stop: int) -> bool:
        s = self.split(start)[1].split(stop - start)[0].to_str()
        return s == s[::-1]
