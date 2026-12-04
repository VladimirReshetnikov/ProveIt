"""Persistent saturation cost trees; exact reference implementation.

The independent piecewise-linear profile backend is in profile_tree.py.
All public numeric inputs are converted to fractions.Fraction. Complexity
bounds count arithmetic/comparisons and immutable node allocations, not bits.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Iterable, Optional

from profile_tree import Profile

_stats = {"sequence_nodes": 0, "sequence_visits": 0, "summary_compositions": 0}


def reset_stats():
    for key in _stats:
        _stats[key] = 0


def get_stats():
    return dict(_stats)


def clip(z, low, high):
    return min(high, max(low, z))


@dataclass(frozen=True, slots=True)
class Event:
    """z=a*x+b; y=clip(z,low,high).

    cost = holding*y + under*(low-z)_+ + over*(z-high)_+ + fixed.
    Rates may be signed. a is strictly positive; bounds are finite.
    """
    a: Q = Q(1)
    b: Q = Q(0)
    low: Q = Q(0)
    high: Q = Q(1)
    holding: Q = Q(0)
    under: Q = Q(0)
    over: Q = Q(0)
    fixed: Q = Q(0)

    def __post_init__(self):
        for name in self.__dataclass_fields__:
            object.__setattr__(self, name, Q(getattr(self, name)))
        if self.a <= 0 or self.low > self.high:
            raise ValueError("require a > 0 and low <= high")

    def run(self, x):
        x = Q(x)
        z = self.a*x + self.b
        y = clip(z, self.low, self.high)
        cost = (self.holding*y + self.under*max(self.low-z, 0)
                + self.over*max(z-self.high, 0) + self.fixed)
        return y, cost

    @property
    def nonnegative(self):
        """Sufficient and exact all-real-input condition for this leaf cost."""
        return (self.under >= 0 and self.over >= 0 and
                min(self.holding*self.low, self.holding*self.high)
                + self.fixed >= 0)


@dataclass(frozen=True, slots=True)
class Summary:
    a: Q
    b: Q
    low: Q
    high: Q
    cost: Profile

    def state(self, x):
        return clip(self.a*x+self.b, self.low, self.high)

    def run(self, x):
        x = Q(x)
        return self.state(x), self.cost.eval(x)

    @classmethod
    def leaf(cls, e: Event):
        a, b, lo, hi = e.a, e.b, e.low, e.high
        p, q = (lo-b)/a, (hi-b)/a
        lm, lb = -e.under*a, e.holding*lo+e.under*(lo-b)+e.fixed
        mm, mb = e.holding*a, e.holding*b+e.fixed
        rm, rb = e.over*a, e.holding*hi+e.over*(b-hi)+e.fixed
        if lo == hi:
            profile = Profile.from_pieces(lm, lb, [(p, rm, rb)])
            return cls(Q(1), Q(0), lo, hi, profile)
        profile = Profile.from_pieces(lm, lb, [(p, mm, mb), (q, rm, rb)])
        return cls(a, b, lo, hi, profile)


def compose(first: Summary, second: Summary) -> Summary:
    """Execute first, then second. No scan of either profile occurs."""
    _stats["summary_compositions"] += 1
    if first.low == first.high:
        c = first.low
        out = second.state(c)
        profile = first.cost.add_constant(second.cost.eval(c))
        return Summary(Q(1), Q(0), out, out, profile)
    left = (first.low-first.b)/first.a
    right = (first.high-first.b)/first.a
    slope, intercept = first.cost.line_at((left+right)/2)
    middle = second.cost.transform(first.a, first.b, slope, intercept)
    profile = first.cost.splice(
        left, right, middle,
        left_add=second.cost.eval(first.low),
        right_add=second.cost.eval(first.high))
    lo = second.state(first.low)
    hi = second.state(first.high)
    if lo == hi:
        return Summary(Q(1), Q(0), lo, hi, profile)
    return Summary(second.a*first.a, second.a*first.b+second.b,
                   lo, hi, profile)


@dataclass(frozen=True, slots=True)
class _Node:
    n: int
    height: int
    left: Optional['_Node']
    right: Optional['_Node']
    event: Optional[Event]
    forward: Summary
    backward: Summary
    nonnegative: bool
    reversed: bool = False


def _height(node):
    return 0 if node is None else node.height


def _leaf(event):
    _stats["sequence_nodes"] += 1
    summary = Summary.leaf(event)
    return _Node(1, 1, None, None, event, summary, summary, event.nonnegative)


def _make(left, right):
    if left is None:
        return right
    if right is None:
        return left
    _stats["sequence_nodes"] += 1
    return _Node(left.n+right.n, max(left.height, right.height)+1,
                 left, right, None,
                 compose(left.forward, right.forward),
                 compose(right.backward, left.backward),
                 left.nonnegative and right.nonnegative)


def _flip(node):
    if node is None or node.n == 1:
        return node
    _stats["sequence_nodes"] += 1
    return _Node(node.n, node.height, node.right, node.left, None,
                 node.backward, node.forward, node.nonnegative,
                 not node.reversed)


def _children(node):
    if node.reversed:
        return _flip(node.left), _flip(node.right)
    return node.left, node.right


def _balance(left, right):
    hl, hr = _height(left), _height(right)
    if hl > hr+1:
        ll, lr = _children(left)
        if _height(ll) >= _height(lr):
            return _make(ll, _make(lr, right))
        lrl, lrr = _children(lr)
        return _make(_make(ll, lrl), _make(lrr, right))
    if hr > hl+1:
        rl, rr = _children(right)
        if _height(rr) >= _height(rl):
            return _make(_make(left, rl), rr)
        rll, rlr = _children(rl)
        return _make(_make(left, rll), _make(rlr, rr))
    return _make(left, right)


def _join(left, right):
    _stats["sequence_visits"] += 1
    if left is None:
        return right
    if right is None:
        return left
    if left.height > right.height+1:
        ll, lr = _children(left)
        return _balance(ll, _join(lr, right))
    if right.height > left.height+1:
        rl, rr = _children(right)
        return _balance(_join(left, rl), rr)
    return _make(left, right)


def _split(node, index):
    _stats["sequence_visits"] += 1
    if node is None:
        return None, None
    if index == 0:
        return None, node
    if index == node.n:
        return node, None
    left, right = _children(node)
    if index < left.n:
        a, b = _split(left, index)
        return a, _join(b, right)
    if index == left.n:
        return left, right
    a, b = _split(right, index-left.n)
    return _join(left, a), b


def _replace(node, index, event):
    _stats["sequence_visits"] += 1
    if node.n == 1:
        return _leaf(event)
    left, right = _children(node)
    if index < left.n:
        return _make(_replace(left, index, event), right)
    return _make(left, _replace(right, index-left.n, event))


def _build(events, left, right):
    if left == right:
        return None
    if right-left == 1:
        return _leaf(events[left])
    mid = (left+right)//2
    return _make(_build(events, left, mid), _build(events, mid, right))


def _cover(node, lo, hi, reverse=False):
    """Read-only range traversal; does not push tags by allocating nodes."""
    if node is None or lo == hi:
        return
    _stats["sequence_visits"] += 1
    if lo == 0 and hi == node.n:
        yield node.backward if reverse else node.forward
        return
    left, right = ((node.right, node.left) if reverse
                   else (node.left, node.right))
    child_reverse = reverse ^ node.reversed
    ln = left.n
    if lo < ln:
        yield from _cover(left, lo, min(hi, ln), child_reverse)
    if hi > ln:
        yield from _cover(right, max(0, lo-ln), hi-ln, child_reverse)


def _events(node, reverse=False):
    if node is None:
        return
    if node.n == 1:
        yield node.event
        return
    left, right = ((node.right, node.left) if reverse
                   else (node.left, node.right))
    cr = reverse ^ node.reversed
    yield from _events(left, cr)
    yield from _events(right, cr)


@dataclass(frozen=True, slots=True)
class SaturationTree:
    _root: Optional[_Node] = None

    @classmethod
    def from_events(cls, events: Iterable[Event]):
        items = list(events)
        if any(not isinstance(e, Event) for e in items):
            raise TypeError("events must be Event instances")
        return cls(_build(items, 0, len(items)))

    def __len__(self):
        return 0 if self._root is None else self._root.n

    def terminal(self, x):
        x = Q(x)
        return x if self._root is None else self._root.forward.state(x)

    def run(self, x, start=0, stop=None):
        """Return (terminal state, accumulated cost) over [start,stop)."""
        if stop is None:
            stop = len(self)
        if not 0 <= start <= stop <= len(self):
            raise IndexError("invalid event range")
        state, cost = Q(x), Q(0)
        for summary in _cover(self._root, start, stop):
            cost += summary.cost.eval(state)
            state = summary.state(state)
        return state, cost

    def replace(self, index, event):
        if not 0 <= index < len(self):
            raise IndexError(index)
        if not isinstance(event, Event):
            raise TypeError("event must be an Event")
        return SaturationTree(_replace(self._root, index, event))

    def split(self, index):
        if not 0 <= index <= len(self):
            raise IndexError(index)
        a, b = _split(self._root, index)
        return SaturationTree(a), SaturationTree(b)

    def concat(self, other):
        return SaturationTree(_join(self._root, other._root))

    def slice(self, start, stop):
        if not 0 <= start <= stop <= len(self):
            raise IndexError("invalid event range")
        a, _ = self.split(stop)
        _, middle = a.split(start)
        return middle

    def splice(self, start, stop, replacement):
        if not 0 <= start <= stop <= len(self):
            raise IndexError("invalid event range")
        a, suffix = self.split(stop)
        prefix, _ = a.split(start)
        return prefix.concat(replacement).concat(suffix)

    def insert(self, index, event):
        return self.splice(index, index, SaturationTree.from_events([event]))

    def delete(self, index):
        return self.splice(index, index+1, SaturationTree())

    def reverse(self):
        return SaturationTree(_flip(self._root))

    def reverse_range(self, start, stop):
        if not 0 <= start <= stop <= len(self):
            raise IndexError("invalid event range")
        a, suffix = self.split(stop)
        prefix, middle = a.split(start)
        return prefix.concat(middle.reverse()).concat(suffix)

    def first_budget_excess(self, x, budget):
        """First zero-based event where cumulative cost > nonnegative budget.

        Requires nonnegative event costs for every real starting state.
        Returns None if the total stays within budget.
        """
        x, budget = Q(x), Q(budget)
        if budget < 0:
            raise ValueError("budget must be nonnegative")
        node = self._root
        if node is None:
            return None
        if not node.nonnegative:
            raise ValueError("budget search requires nonnegative leaf costs")
        if node.forward.cost.eval(x) <= budget:
            return None
        offset, rev = 0, False
        while node.n > 1:
            _stats["sequence_visits"] += 1
            left, right = ((node.right, node.left) if rev
                           else (node.left, node.right))
            cr = rev ^ node.reversed
            summary = left.backward if cr else left.forward
            cost = summary.cost.eval(x)
            if cost > budget:
                node, rev = left, cr
            else:
                budget -= cost
                x = summary.state(x)
                offset += left.n
                node, rev = right, cr
        return offset

    def events(self):
        """Explicit O(n) materialization, used only for output/testing."""
        return list(_events(self._root))

    def profile(self):
        return Profile.linear(0, 0) if self._root is None else self._root.forward.cost

    def assert_valid(self):
        """Expensive structural validation, deliberately outside API bounds."""
        seen = set()
        def visit(node):
            if node is None or id(node) in seen:
                return
            seen.add(id(node))
            if node.n == 1:
                assert node.height == 1 and node.event is not None
                assert node.left is None and node.right is None
            else:
                assert node.event is None
                assert abs(node.left.height-node.right.height) <= 1
                assert node.height == max(node.left.height,node.right.height)+1
                assert node.n == node.left.n+node.right.n
                visit(node.left)
                visit(node.right)
            node.forward.cost.assert_valid()
            node.backward.cost.assert_valid()
        visit(self._root)


def simulate(events, x):
    """Independent linear-time semantic oracle."""
    state, cost = Q(x), Q(0)
    for event in events:
        state, increment = event.run(state)
        cost += increment
    return state, cost
