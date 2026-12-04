"""TurnoverTree: persistent fixed-universe top-k under interval affine actions.

Smaller (priority, key) pairs are selected. All affine slopes must be positive.
Two executable repair backends are provided:
  swap:  O((c+1) log(n+1)) time and allocated nodes;
  batch: O(H(c+1) log(H(c+1)+1)) time, O(H(c+1)) nodes,
         H(d) = d log(1+n/d), using Python's ordinary heapq.
The paper's O(H(c+1)) time backend uses a published linear heap-selection
primitive; this module deliberately does not mislabel heapq as that primitive.
Arithmetic-operation bounds exclude Python integer/rational bit costs.
"""

from __future__ import annotations

from dataclasses import dataclass
import heapq
import math
from typing import Any, Iterable, Iterator, Optional, Sequence


def _finite(x: Any) -> bool:
    # Exact integers/Fractions do not go through float conversion.
    # Other scalar implementations must obey the documented finite ordered-field contract.
    return not isinstance(x, float) or math.isfinite(x)


@dataclass
class Work:
    nodes: int = 0
    views: int = 0
    range_visits: int = 0
    repair_visits: int = 0
    virtual_nodes: int = 0
    heap_pops: int = 0
    selection_items: int = 0
    rounds: int = 0
    exchanges: int = 0


@dataclass(frozen=True, slots=True)
class View:
    size: int
    key: Optional[int] = None
    left: Optional[View] = None
    right: Optional[View] = None


@dataclass(frozen=True, slots=True)
class Node:
    lo: int
    hi: int
    n: int
    count: int
    left: Optional[Node]
    right: Optional[Node]
    value: Any
    max_in: Optional[tuple]
    min_out: Optional[tuple]
    selected_sum: Any
    tag_a: Any
    tag_b: Any
    in_nodes: int
    out_nodes: int
    view: Optional[View]


def _smallest(a: Optional[tuple], b: Optional[tuple]) -> Optional[tuple]:
    return b if a is None else a if b is None else min(a, b)


def _largest(a: Optional[tuple], b: Optional[tuple]) -> Optional[tuple]:
    return b if a is None else a if b is None else max(a, b)


def _act_pair(p: Optional[tuple], a: Any, b: Any) -> Optional[tuple]:
    return None if p is None else (a * p[0] + b, p[1])


def _join_view(a: Optional[View], b: Optional[View], work: Work) -> Optional[View]:
    if a is None:
        return b
    if b is None:
        return a
    work.views += 1
    return View(a.size + b.size, left=a, right=b)


def _leaf(i: int, value: Any, chosen: bool, work: Work, real: bool = True) -> Node:
    work.nodes += 1
    if not real:
        return Node(i, i+1, 0, 0, None, None, None, None, None, 0, 1, 0, 0, 0, None)
    view = View(1, key=i) if chosen else None
    work.views += int(chosen)
    return Node(i, i+1, 1, int(chosen), None, None, value,
                (value, i) if chosen else None,
                None if chosen else (value, i), value if chosen else 0,
                1, 0, int(chosen), int(not chosen), view)


def _branch(l: Node, r: Node, work: Work, a: Any = 1, b: Any = 0) -> Node:
    work.nodes += 1
    count = l.count + r.count
    n = l.n + r.n
    return Node(l.lo, r.hi, n, count, l, r, None,
                _act_pair(_largest(l.max_in, r.max_in), a, b),
                _act_pair(_smallest(l.min_out, r.min_out), a, b),
                a * (l.selected_sum + r.selected_sum) + b * count,
                a, b,
                (1 + l.in_nodes + r.in_nodes) if count else 0,
                (1 + l.out_nodes + r.out_nodes) if n > count else 0,
                _join_view(l.view, r.view, work))


def _tag(t: Node, a: Any, b: Any, work: Work) -> Node:
    if t.n == 0 or (a == 1 and b == 0):
        return t
    work.nodes += 1
    leaf = t.left is None
    return Node(t.lo, t.hi, t.n, t.count, t.left, t.right,
                a * t.value + b if leaf else None,
                _act_pair(t.max_in, a, b), _act_pair(t.min_out, a, b),
                a * t.selected_sum + b * t.count,
                1 if leaf else a * t.tag_a,
                0 if leaf else a * t.tag_b + b,
                t.in_nodes, t.out_nodes, t.view)


def _range(t: Node, lo: int, hi: int, a: Any, b: Any, work: Work) -> Node:
    work.range_visits += 1
    if hi <= t.lo or t.hi <= lo or t.n == 0:
        return t
    if lo <= t.lo and t.hi <= hi:
        return _tag(t, a, b, work)
    assert t.left is not None and t.right is not None
    l = _tag(t.left, t.tag_a, t.tag_b, work)
    r = _tag(t.right, t.tag_a, t.tag_b, work)
    return _branch(_range(l, lo, hi, a, b, work),
                   _range(r, lo, hi, a, b, work), work)


def _flag(t: Node, key: int, chosen: bool, work: Work) -> Node:
    """A label change needs no tag pushing: increasing actions preserve extrema."""
    work.repair_visits += 1
    if t.left is None:
        return t if t.count == int(chosen) else _leaf(key, t.value, chosen, work)
    assert t.right is not None
    if key < t.left.hi:
        l, r = _flag(t.left, key, chosen, work), t.right
    else:
        l, r = t.left, _flag(t.right, key, chosen, work)
    return _branch(l, r, work, t.tag_a, t.tag_b)


def _kth(items: Sequence, k: int, key=lambda x: x, work: Optional[Work] = None):
    """Deterministic median-of-medians selection, zero-based rank."""
    a = list(items)
    if not 0 <= k < len(a):
        raise ValueError("invalid selection rank")
    while True:
        if work is not None:
            work.selection_items += len(a)
        if len(a) <= 5:
            return sorted(a, key=key)[k]
        medians = [sorted(a[j:j+5], key=key)[len(a[j:j+5])//2]
                   for j in range(0, len(a), 5)]
        pivot = key(_kth(medians, len(medians)//2, key, work))
        less, equal, more = [], [], []
        for item in a:
            q = key(item)
            (less if q < pivot else more if q > pivot else equal).append(item)
        if k < len(less):
            a = less
        elif k < len(less) + len(equal):
            return equal[k-len(less)]
        else:
            k -= len(less) + len(equal)
            a = more


def _take(items: Sequence, k: int, key, work: Work) -> list:
    if k == 0:
        return []
    if k >= len(items):
        return list(items)
    pivot = key(_kth(items, k-1, key, work))
    # All callers supply unique keys.
    return [x for x in items if key(x) <= pivot]


@dataclass(slots=True)
class _Frame:
    node: Node
    outer_a: Any
    outer_b: Any
    index: int
    kind: str
    key: tuple
    left: Optional[_Frame] = None
    right: Optional[_Frame] = None
    desired: Optional[bool] = None

    def pair(self) -> tuple:
        p = self.node.min_out if self.kind == "out" else self.node.max_in
        assert p is not None
        return (self.outer_a * p[0] + self.outer_b, p[1])


def _frame(t: Node, a: Any, b: Any, index: int, kind: str, work: Work):
    p = t.min_out if kind == "out" else t.max_in
    if p is None:
        return None
    p = (a*p[0]+b, p[1])
    score = p if kind == "out" else (-p[0], -p[1])
    work.virtual_nodes += 1
    return _Frame(t, a, b, index, kind, (*score, index))


def _expand(f: _Frame, work: Work) -> list[_Frame]:
    if f.node.left is None:
        return []
    if f.left is None and f.right is None:
        t = f.node
        a, b = f.outer_a*t.tag_a, f.outer_a*t.tag_b+f.outer_b
        assert t.right is not None
        f.left = _frame(t.left, a, b, 2*f.index, f.kind, work)
        f.right = _frame(t.right, a, b, 2*f.index+1, f.kind, work)
    return [x for x in (f.left, f.right) if x is not None]


def ancestor_budget(capacity: int, d: int) -> int:
    """An integer upper bound on the union of d complete-tree root paths."""
    if not 1 <= d <= capacity:
        raise ValueError("invalid path count")
    h = capacity.bit_length()-1
    return min(2*capacity-1, d*(h-(d.bit_length()-1)+3))


def _extremes(t: Node, d: int, kind: str, work: Work):
    """The theorem's virtual-heap reduction with an ordinary-heap backend.

    This correct executable costs O(H(d) log(H(d)+1)), not O(H(d)).
    Both explored scaffolds include ancestors and frontier children.
    """
    f = _frame(t, 1, 0, 1, kind, work)
    assert f is not None
    eligible_nodes = t.out_nodes if kind == "out" else t.in_nodes
    budget = min(ancestor_budget(t.hi-t.lo, d), eligible_nodes)
    queue = [(f.key, f)]
    leaves = []
    for _ in range(budget):
        _, e = heapq.heappop(queue)
        work.heap_pops += 1
        if e.node.left is None:
            leaves.append(e)
        for child in _expand(e, work):
            heapq.heappush(queue, (child.key, child))
    assert len(leaves) >= d
    key = (lambda x: x.pair()) if kind == "out" else (lambda x: (-x.pair()[0], -x.pair()[1]))
    return _take(leaves, d, key, work), f


def _rebuild(t: Node, f: Optional[_Frame], g: Optional[_Frame], work: Work) -> Node:
    if f is None and g is None:
        return t
    work.repair_visits += 1
    if t.left is None:
        chosen = f.desired if f is not None else None
        if chosen is None and g is not None:
            chosen = g.desired
        if chosen is None or int(chosen) == t.count:
            return t
        return _leaf(t.lo, t.value, chosen, work)
    assert t.right is not None
    l = _rebuild(t.left, f.left if f else None, g.left if g else None, work)
    r = _rebuild(t.right, f.right if f else None, g.right if g else None, work)
    if l is t.left and r is t.right:
        return t
    return _branch(l, r, work, t.tag_a, t.tag_b)


def _repair_swap(t: Node, work: Work):
    entered, left = [], []
    while t.max_in is not None and t.min_out is not None and t.min_out < t.max_in:
        i, j = t.max_in[1], t.min_out[1]
        t = _flag(t, i, False, work)
        t = _flag(t, j, True, work)
        left.append(i)
        entered.append(j)
        work.exchanges += 1
    return t, tuple(entered), tuple(left)


def _repair_batch(t: Node, work: Work):
    if t.max_in is None or t.min_out is None or t.max_in < t.min_out:
        return t, (), ()
    limit = min(t.count, t.n-t.count)
    d = 1
    while True:
        work.rounds += 1
        outgoing, a = _extremes(t, d, "in", work)
        incoming, b = _extremes(t, d, "out", work)
        x_d = min(x.pair() for x in outgoing)
        y_d = max(x.pair() for x in incoming)
        if d == limit or x_d < y_d:
            candidates = outgoing + incoming
            cutoff = _kth(candidates, d-1, lambda x: x.pair(), work).pair()
            enters, exits = [], []
            for f in candidates:
                chosen = f.pair() <= cutoff
                if chosen != bool(f.node.count):
                    f.desired = chosen
                    (enters if chosen else exits).append(f.node.lo)
            assert len(enters) == len(exits)
            work.exchanges = len(enters)
            return _rebuild(t, a, b, work), tuple(enters), tuple(exits)
        d = min(2*d, limit)


@dataclass(frozen=True, slots=True)
class Change:
    version: TurnoverTree
    entered: tuple[int, ...]
    left: tuple[int, ...]
    work: Work


@dataclass(frozen=True, slots=True)
class TurnoverTree:
    root: Node
    n: int
    k: int

    @classmethod
    def build(cls, priorities: Sequence, k: int) -> TurnoverTree:
        values = list(priorities)
        n = len(values)
        if n < 1 or not 0 <= k <= n:
            raise ValueError("require n >= 1 and 0 <= k <= n")
        if not all(_finite(x) for x in values):
            raise ValueError("priorities must be finite")
        work = Work()
        cutoff = _kth([(x, i) for i, x in enumerate(values)], k-1, work=work) if k else None
        cap = 1 << (n-1).bit_length()
        def rec(lo, hi):
            if hi-lo == 1:
                if lo >= n:
                    return _leaf(lo, None, False, work, False)
                return _leaf(lo, values[lo], cutoff is not None and (values[lo], lo) <= cutoff, work)
            mid = (lo+hi)//2
            return _branch(rec(lo, mid), rec(mid, hi), work)
        return cls(rec(0, cap), n, k)

    def fork(self) -> TurnoverTree:
        return self

    def selected(self) -> tuple[int, ...]:
        """Selected IDs in key order, O(k) through the compressed projection."""
        result = []
        stack = [self.root.view] if self.root.view else []
        while stack:
            v = stack.pop()
            if v.key is not None:
                result.append(v.key)
            else:
                assert v.left is not None and v.right is not None
                stack.extend((v.right, v.left))
        return tuple(result)

    @property
    def selected_sum(self):
        return self.root.selected_sum

    def priority(self, key: int):
        if not 0 <= key < self.n:
            raise IndexError(key)
        t, a, b = self.root, 1, 0
        while t.left is not None:
            a, b = a*t.tag_a, a*t.tag_b+b
            assert t.right is not None
            t = t.left if key < t.left.hi else t.right
        return a*t.value+b

    def contains(self, key: int) -> bool:
        if not 0 <= key < self.n:
            return False
        t = self.root
        while t.left is not None:
            assert t.right is not None
            t = t.left if key < t.left.hi else t.right
        return bool(t.count)

    def rank(self, key: int) -> int:
        """Number of selected IDs strictly below key."""
        if key <= 0:
            return 0
        if key >= self.n:
            return self.k
        t, count = self.root, 0
        while t.left is not None:
            assert t.right is not None
            if key < t.left.hi:
                t = t.left
            else:
                count += t.left.count
                t = t.right
        return count

    def select_id(self, index: int) -> int:
        if not 0 <= index < self.k:
            raise IndexError(index)
        v = self.root.view
        assert v is not None
        while v.key is None:
            assert v.left is not None and v.right is not None
            if index < v.left.size:
                v = v.left
            else:
                index -= v.left.size
                v = v.right
        return v.key

    def actions(self, actions: Iterable[tuple[int, int, Any, Any]], backend: str = "swap") -> Change:
        """Apply an atomic batch; repair only its final top-k membership."""
        if backend not in ("swap", "batch"):
            raise ValueError("backend must be 'swap' or 'batch'")
        actions = list(actions)
        for lo, hi, a, b in actions:
            if not 0 <= lo <= hi <= self.n or not _finite(a) or not _finite(b) or not a > 0:
                raise ValueError("invalid interval or nonpositive slope")
        work, t = Work(), self.root
        for lo, hi, a, b in actions:
            if lo != hi and (a != 1 or b != 0):
                # The full real universe may have padded empty leaves.
                t = _tag(t, a, b, work) if lo == 0 and hi == self.n else _range(t, lo, hi, a, b, work)
        t, entered, left = (_repair_swap if backend == "swap" else _repair_batch)(t, work)
        return Change(TurnoverTree(t, self.n, self.k), entered, left, work)

    def affine(self, lo: int, hi: int, a: Any, b: Any = 0, backend: str = "swap") -> Change:
        return self.actions([(lo, hi, a, b)], backend)

    def assign(self, key: int, value: Any, backend: str = "swap") -> Change:
        return self.affine(key, key+1, 1, value-self.priority(key), backend)

    def resize(self, k: int, backend: str = "swap") -> Change:
        if not 0 <= k <= self.n or backend not in ("swap", "batch"):
            raise ValueError("invalid quota or backend")
        delta = k-self.k
        work, t = Work(), self.root
        if not delta:
            return Change(self, (), (), work)
        chosen = delta > 0
        ids = []
        if backend == "swap":
            for _ in range(abs(delta)):
                p = t.min_out if chosen else t.max_in
                assert p is not None
                ids.append(p[1])
                t = _flag(t, p[1], chosen, work)
        else:
            leaves, f = _extremes(t, abs(delta), "out" if chosen else "in", work)
            for leaf in leaves:
                leaf.desired = chosen
                ids.append(leaf.node.lo)
            t = _rebuild(t, f, None, work)
        return Change(TurnoverTree(t, self.n, k), tuple(ids) if chosen else (),
                      () if chosen else tuple(ids), work)

    def validate(self) -> None:
        """Full O(n log(n+1)) diagnostic, excluded from operation bounds."""
        values = [(self.priority(i), i) for i in range(self.n)]
        expected = tuple(sorted(i for _, i in sorted(values)[:self.k]))
        assert self.selected() == expected
        assert self.root.count == self.k
        assert self.selected_sum == sum(self.priority(i) for i in expected)
        assert self.root.max_in is None or self.root.min_out is None or self.root.max_in < self.root.min_out
        def rec(t):
            assert (t.view.size if t.view else 0) == t.count
            if t.left is not None:
                assert t.right is not None
                rec(t.left)
                rec(t.right)
                assert t.count == t.left.count+t.right.count
                assert t.n == t.left.n+t.right.n
                assert t.max_in == _act_pair(_largest(t.left.max_in, t.right.max_in), t.tag_a, t.tag_b)
                assert t.min_out == _act_pair(_smallest(t.left.min_out, t.right.min_out), t.tag_a, t.tag_b)
        rec(self.root)

