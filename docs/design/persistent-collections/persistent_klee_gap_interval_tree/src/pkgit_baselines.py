"""Baseline Persistent Augmented Interval Tree (matching Durable7's IntervalTree /
PersistentIntervalMap architecture) for differential testing & scaling benchmarks.

Supports:
  - insert / delete: O(log n)
  - stab(x): O(k log n) / Theta(n) worst-case (must enumerate overlapping intervals)
  - klee_measure / peak_overlap / longest_free_gap / earliest_free_slot:
    Theta(n log n) sweep-line over active intervals
"""

from __future__ import annotations

from typing import List, Optional, Tuple


class _ITNode:
    __slots__ = ("lo", "hi", "weight", "count", "max_hi", "left", "right", "height")

    def __init__(
        self,
        lo: float,
        hi: float,
        weight: float,
        count: int,
        max_hi: float,
        left: Optional[_ITNode],
        right: Optional[_ITNode],
        height: int,
    ) -> None:
        self.lo = lo
        self.hi = hi
        self.weight = weight
        self.count = count
        self.max_hi = max_hi
        self.left = left
        self.right = right
        self.height = height


def _h(n: Optional[_ITNode]) -> int:
    return 0 if n is None else n.height


def _mk(lo: float, hi: float, w: float, c: int, l: Optional[_ITNode], r: Optional[_ITNode]) -> _ITNode:
    mh = hi
    if l is not None and l.max_hi > mh:
        mh = l.max_hi
    if r is not None and r.max_hi > mh:
        mh = r.max_hi
    hl = _h(l)
    hr = _h(r)
    return _ITNode(lo, hi, w, c, mh, l, r, (hl if hl > hr else hr) + 1)


def _bal(lo: float, hi: float, w: float, c: int, l: Optional[_ITNode], r: Optional[_ITNode]) -> _ITNode:
    hl, hr = _h(l), _h(r)
    if hl > hr + 1:
        assert l is not None
        if _h(l.left) >= _h(l.right):
            return _mk(l.lo, l.hi, l.weight, l.count, l.left, _mk(lo, hi, w, c, l.right, r))
        lr = l.right
        assert lr is not None
        return _mk(
            lr.lo, lr.hi, lr.weight, lr.count,
            _mk(l.lo, l.hi, l.weight, l.count, l.left, lr.left),
            _mk(lo, hi, w, c, lr.right, r),
        )
    if hr > hl + 1:
        assert r is not None
        if _h(r.right) >= _h(r.left):
            return _mk(r.lo, r.hi, r.weight, r.count, _mk(lo, hi, w, c, l, r.left), r.right)
        rl = r.left
        assert rl is not None
        return _mk(
            rl.lo, rl.hi, rl.weight, rl.count,
            _mk(lo, hi, w, c, l, rl.left),
            _mk(r.lo, r.hi, r.weight, r.count, rl.right, r.right),
        )
    return _mk(lo, hi, w, c, l, r)


def _ins(node: Optional[_ITNode], lo: float, hi: float, w: float) -> _ITNode:
    if node is None:
        return _mk(lo, hi, w, 1, None, None)
    key = (lo, hi, w)
    nkey = (node.lo, node.hi, node.weight)
    if key == nkey:
        return _mk(node.lo, node.hi, node.weight, node.count + 1, node.left, node.right)
    if key < nkey:
        return _bal(node.lo, node.hi, node.weight, node.count, _ins(node.left, lo, hi, w), node.right)
    return _bal(node.lo, node.hi, node.weight, node.count, node.left, _ins(node.right, lo, hi, w))


def _pop_min(node: _ITNode) -> Tuple[_ITNode, Optional[_ITNode]]:
    if node.left is None:
        return node, node.right
    m, nl = _pop_min(node.left)
    return m, _bal(node.lo, node.hi, node.weight, node.count, nl, node.right)


def _del(node: Optional[_ITNode], lo: float, hi: float, w: float) -> Optional[_ITNode]:
    if node is None:
        raise ValueError("Interval not found")
    key = (lo, hi, w)
    nkey = (node.lo, node.hi, node.weight)
    if key < nkey:
        return _bal(node.lo, node.hi, node.weight, node.count, _del(node.left, lo, hi, w), node.right)
    if key > nkey:
        return _bal(node.lo, node.hi, node.weight, node.count, node.left, _del(node.right, lo, hi, w))
    if node.count > 1:
        return _mk(node.lo, node.hi, node.weight, node.count - 1, node.left, node.right)
    if node.left is None:
        return node.right
    if node.right is None:
        return node.left
    succ, nr = _pop_min(node.right)
    return _bal(succ.lo, succ.hi, succ.weight, succ.count, node.left, nr)


def _stab_collect(node: Optional[_ITNode], x: float, out: List[Tuple[int, float]]) -> None:
    if node is None or node.max_hi <= x:
        return
    _stab_collect(node.left, x, out)
    if node.lo <= x < node.hi:
        out.append((node.count, node.weight * node.count))
    if node.lo <= x:
        _stab_collect(node.right, x, out)


def _collect_all(node: Optional[_ITNode], out: List[Tuple[float, float, float, int]]) -> None:
    if node is None:
        return
    _collect_all(node.left, out)
    out.append((node.lo, node.hi, node.weight, node.count))
    _collect_all(node.right, out)


class PersistentIntervalTreeBaseline:
    """Standard max-high augmented persistent interval tree baseline."""

    __slots__ = ("_root",)

    def __init__(self, root: Optional[_ITNode] = None) -> None:
        self._root = root

    @classmethod
    def empty(cls) -> PersistentIntervalTreeBaseline:
        return cls(None)

    def insert(self, lo: float, hi: float, weight: float = 1.0) -> PersistentIntervalTreeBaseline:
        return PersistentIntervalTreeBaseline(_ins(self._root, lo, hi, weight))

    def delete(self, lo: float, hi: float, weight: float = 1.0) -> PersistentIntervalTreeBaseline:
        return PersistentIntervalTreeBaseline(_del(self._root, lo, hi, weight))

    def stab(self, x: float) -> Tuple[int, float]:
        out: List[Tuple[int, float]] = []
        _stab_collect(self._root, x, out)
        return sum(c for c, _ in out), sum(w for _, w in out)

    def _sweep_events(self, a: Optional[float] = None, b: Optional[float] = None) -> List[Tuple[float, int, float]]:
        items: List[Tuple[float, float, float, int]] = []
        _collect_all(self._root, items)
        ev: List[Tuple[float, int, float]] = []
        for lo, hi, w, c in items:
            if a is not None and b is not None:
                lo = max(lo, a)
                hi = min(hi, b)
                if lo >= hi:
                    continue
            ev.append((lo, c, w * c))
            ev.append((hi, -c, -w * c))
        ev.sort(key=lambda t: t[0])
        return ev

    def klee_measure(self) -> float:
        ev = self._sweep_events()
        cov = 0
        total = 0.0
        prev = None
        i = 0
        m = len(ev)
        while i < m:
            x = ev[i][0]
            if prev is not None and cov > 0:
                total += x - prev
            while i < m and ev[i][0] == x:
                cov += ev[i][1]
                i += 1
            prev = x
        return total

    def peak_overlap_range(self, a: float, b: float) -> float:
        ev = self._sweep_events(a, b)
        w = 0.0
        best = 0.0
        i = 0
        m = len(ev)
        while i < m:
            x = ev[i][0]
            while i < m and ev[i][0] == x:
                w += ev[i][2]
                i += 1
            if x < b and w > best:
                best = w
        return best

    def earliest_free_slot(self, a: float, b: float, min_len: float) -> Optional[Tuple[float, float]]:
        ev = self._sweep_events(a, b)
        cov = 0
        free_start: Optional[float] = a
        i = 0
        m = len(ev)
        while i < m:
            x = ev[i][0]
            if cov == 0 and free_start is not None and x - free_start >= min_len:
                return (free_start, free_start + min_len)
            while i < m and ev[i][0] == x:
                cov += ev[i][1]
                i += 1
            if cov == 0:
                if free_start is None:
                    free_start = x
            else:
                free_start = None
        if cov == 0 and free_start is not None and b - free_start >= min_len:
            return (free_start, free_start + min_len)
        return None
