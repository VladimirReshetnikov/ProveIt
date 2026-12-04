"""Persistent sensitivity frontier for scaling one frozen key interval.

``Frontier.build(base, lo, hi)`` assumes all base priorities are strictly
positive rational numbers. It constructs all bottom-k membership states for
dividing priorities in [lo, hi) by a positive rational multiplier. Its cost is
O((d+1) log(n+1)) arithmetic operations and new nodes, where
d = min(k, n-k, hi-lo, n-(hi-lo)). No population scan is performed by default.
Set ``check_positive=True`` for a separate O(n) precondition check.

Ties, including coincident transition ratios, follow the core's (priority,key)
ordering exactly. A sample handle costs O(log(d+2)) to locate and enumerates
its k IDs in O(k). Constructing a full weighted version additionally costs
O(log(n+1)) for its interval tag; it performs no top-k repair.

The stored auxiliary roots contain BASE priorities and parameter-dependent
membership flags. They are private: they are not ordinary TurnoverTree
versions until the requested scaling tag has been applied.
"""

from __future__ import annotations

from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
from numbers import Rational
from typing import Optional

from turnovertree import Node, TurnoverTree, View, Work, _flag, _range, _tag


def _positive_rational(value) -> Fraction:
    if not isinstance(value, Rational):
        raise TypeError("frontier priorities and multipliers must be rational")
    value = Fraction(value)
    if value <= 0:
        raise ValueError("frontier priorities and multipliers must be positive")
    return value


def _check_positive(t: Node, a=1, b=0) -> None:
    """Optional O(n) validation, deliberately outside the construction bound."""
    if not t.n:
        return
    if t.left is None:
        _positive_rational(a*t.value+b)
        return
    assert t.right is not None
    aa, bb = a*t.tag_a, a*t.tag_b+b
    _check_positive(t.left, aa, bb)
    _check_positive(t.right, aa, bb)


def _extreme(t: Node, lo: int, hi: int, kind: str, work: Work,
             a=1, b=0) -> Optional[tuple]:
    """Range max-selected or min-unselected, carrying ancestor affine tags."""
    work.range_visits += 1
    if hi <= t.lo or t.hi <= lo or not t.n:
        return None
    cached = t.max_in if kind == "in" else t.min_out
    if cached is None:
        return None
    if lo <= t.lo and t.hi <= hi:
        return a*cached[0]+b, cached[1]
    assert t.left is not None and t.right is not None
    aa, bb = a*t.tag_a, a*t.tag_b+b
    left = _extreme(t.left, lo, hi, kind, work, aa, bb)
    right = _extreme(t.right, lo, hi, kind, work, aa, bb)
    if left is None:
        return right
    if right is None:
        return left
    return max(left, right) if kind == "in" else min(left, right)


def _outside(t: Node, lo: int, hi: int, n: int, kind: str,
             work: Work) -> Optional[tuple]:
    left = _extreme(t, 0, lo, kind, work) if lo else None
    right = _extreme(t, hi, n, kind, work) if hi < n else None
    if left is None:
        return right
    if right is None:
        return left
    return max(left, right) if kind == "in" else min(left, right)


@dataclass(frozen=True, slots=True)
class SampleHandle:
    """A membership-only immutable handle; enumeration follows the compact view."""

    view: Optional[View]

    @property
    def size(self) -> int:
        return self.view.size if self.view else 0

    def selected(self) -> tuple[int, ...]:
        result = []
        stack = [self.view] if self.view else []
        while stack:
            v = stack.pop()
            if v.key is not None:
                result.append(v.key)
            else:
                assert v.left is not None and v.right is not None
                stack.extend((v.right, v.left))
        return tuple(result)


@dataclass(frozen=True, slots=True)
class Frontier:
    """All membership changes under one interval's positive rescaling."""

    base: TurnoverTree
    lo: int
    hi: int
    r_min: int
    # An event has order (ratio, 0) if the higher-I-count state wins the tie,
    # and (ratio, 2) otherwise. Query (lambda, 1) implements exact tie rules.
    _events: tuple[tuple[Fraction, int], ...]
    _roots: tuple[Node, ...]
    work: Work

    @classmethod
    def build(cls, base: TurnoverTree, lo: int, hi: int, *,
              check_positive: bool = False) -> Frontier:
        if not 0 <= lo <= hi <= base.n:
            raise ValueError("invalid frontier interval")
        if check_positive:
            _check_positive(base.root)
        n, k, m = base.n, base.k, hi-lo
        r_min, r_max = max(0, k-(n-m)), min(k, m)
        d = r_max-r_min
        initial = base.rank(hi)-base.rank(lo)-r_min
        roots: list[Optional[Node]] = [None]*(d+1)
        events: list[Optional[tuple[Fraction, int]]] = [None]*d
        roots[initial] = base.root
        work = Work()

        def event(a: tuple, b: tuple) -> tuple[Fraction, int]:
            ratio = _positive_rational(a[0])/_positive_rational(b[0])
            return ratio, 0 if a[1] < b[1] else 2

        # Increasing lambda promotes an unselected interval item and demotes
        # a selected complementary item. Priorities remain unscaled here.
        t = base.root
        for i in range(initial, d):
            incoming = _extreme(t, lo, hi, "out", work)
            outgoing = _outside(t, lo, hi, n, "in", work)
            assert incoming is not None and outgoing is not None
            events[i] = event(incoming, outgoing)
            t = _flag(t, outgoing[1], False, work)
            t = _flag(t, incoming[1], True, work)
            work.exchanges += 1
            roots[i+1] = t

        # The downward branch starts from the same retained base. Record its
        # events in the opposite (increasing-lambda) direction.
        t = base.root
        for i in range(initial-1, -1, -1):
            outgoing = _extreme(t, lo, hi, "in", work)
            incoming = _outside(t, lo, hi, n, "out", work)
            assert outgoing is not None and incoming is not None
            events[i] = event(outgoing, incoming)
            t = _flag(t, outgoing[1], False, work)
            t = _flag(t, incoming[1], True, work)
            work.exchanges += 1
            roots[i] = t

        assert all(t is not None for t in roots)
        assert all(e is not None for e in events)
        rr = tuple(t for t in roots if t is not None)
        ee = tuple(e for e in events if e is not None)
        # With coincident ratios, incoming keys increase and outgoing keys
        # decrease, so tie-winning events (0) precede tie-losing events (2).
        if any(a > b for a, b in zip(ee, ee[1:])):
            raise ValueError("frontier precondition violated: positive base priorities required")
        assert work.exchanges == d
        return cls(base, lo, hi, r_min, ee, rr, work)

    @property
    def transitions(self) -> int:
        """Number of exchanges across the complete parameter sweep."""
        return len(self._events)

    @property
    def breakpoints(self) -> tuple[Fraction, ...]:
        """Transition ratios in sorted order, with multiplicity; O(d) output."""
        return tuple(e[0] for e in self._events)

    def _locate(self, multiplier) -> tuple[Fraction, Node]:
        multiplier = _positive_rational(multiplier)
        i = bisect_right(self._events, (multiplier, 1))
        return multiplier, self._roots[i]

    def sample(self, multiplier) -> SampleHandle:
        """O(log(d+2)) lookup; the returned handle enumerates IDs in O(k)."""
        _, root = self._locate(multiplier)
        return SampleHandle(root.view)

    def full_version(self, multiplier, *, work: Optional[Work] = None) -> TurnoverTree:
        """Materialize the tagged version in O(log(d+2)+log(n+1)); no repair."""
        multiplier, root = self._locate(multiplier)
        work = Work() if work is None else work
        if self.lo != self.hi and multiplier != 1:
            slope = Fraction(1)/multiplier
            root = (_tag(root, slope, 0, work)
                    if self.lo == 0 and self.hi == self.base.n
                    else _range(root, self.lo, self.hi, slope, 0, work))
        return TurnoverTree(root, self.base.n, self.base.k)
