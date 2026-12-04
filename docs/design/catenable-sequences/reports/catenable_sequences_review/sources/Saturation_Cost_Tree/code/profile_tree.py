"""Persistent continuous piecewise-affine profiles, using a lazy AVL tree.

Every breakpoint stores the affine line valid immediately to its right.  The
line on the far left is stored in the Profile handle.  All arithmetic is exact
``fractions.Fraction`` arithmetic.  Complexity counts arithmetic operations,
not bit operations.

Core operations never enumerate breakpoints.  ``breakpoints`` and
``assert_valid`` intentionally do so; they are diagnostics, not query/update
primitives.  Instrumentation is module-global and is intended for single-thread
reproducible tests.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Optional


Q = Fraction
Line = tuple[Fraction, Fraction]
Tag = tuple[Fraction, Fraction, Fraction, Fraction]
Record = tuple[Fraction, Fraction, Fraction]
_ZERO = Q(0)
_ONE = Q(1)
_IDENTITY: Tag = (_ONE, _ZERO, _ZERO, _ZERO)
_COUNTERS = {"new_nodes": 0, "node_visits": 0}


def reset_counters() -> None:
    """Reset allocation and visited-node instrumentation."""
    _COUNTERS["new_nodes"] = 0
    _COUNTERS["node_visits"] = 0


def get_counters() -> dict[str, int]:
    """Return an independent copy of the instrumentation counters."""
    return dict(_COUNTERS)


def _q(value: object) -> Fraction:
    return value if isinstance(value, Fraction) else Q(value)  # type: ignore[arg-type]


def _compose(first: Tag, second: Tag) -> Tag:
    """Apply first, then second, to a profile or a breakpoint record.

    T(a,b,g,d) means H(x) = F(a*x+b) + g*x+d.  Thus composition
    is deliberately not componentwise addition or multiplication.
    """
    if first == _IDENTITY:
        return second
    if second == _IDENTITY:
        return first
    a1, b1, g1, d1 = first
    a2, b2, g2, d2 = second
    return (a1 * a2, a1 * b2 + b1,
            g1 * a2 + g2, g1 * b2 + d1 + d2)


def _line_transform(m: Fraction, b: Fraction, tag: Tag) -> Line:
    a, beta, g, d = tag
    return (a * m + g, beta * m + b + d)


@dataclass(frozen=True, slots=True)
class _Node:
    x: Fraction
    m: Fraction
    b: Fraction
    left: Optional[_Node]
    right: Optional[_Node]
    height: int
    size: int
    tag: Tag


def _height(node: Optional[_Node]) -> int:
    return 0 if node is None else node.height


def _size(node: Optional[_Node]) -> int:
    return 0 if node is None else node.size


def _make(x: Fraction, m: Fraction, b: Fraction,
          left: Optional[_Node], right: Optional[_Node]) -> _Node:
    _COUNTERS["new_nodes"] += 1
    return _Node(x, m, b, left, right,
                 1 + max(_height(left), _height(right)),
                 1 + _size(left) + _size(right), _IDENTITY)


def _apply(node: Optional[_Node], tag: Tag) -> Optional[_Node]:
    if node is None or tag == _IDENTITY:
        return node
    a, beta, _g, _d = tag
    m, b = _line_transform(node.m, node.b, tag)
    _COUNTERS["new_nodes"] += 1
    return _Node((node.x - beta) / a, m, b, node.left, node.right,
                 node.height, node.size, _compose(node.tag, tag))


def _expose(node: _Node) -> tuple[Fraction, Fraction, Fraction,
                                  Optional[_Node], Optional[_Node]]:
    """Expose a root in its current coordinate frame without mutating it."""
    _COUNTERS["node_visits"] += 1
    return (node.x, node.m, node.b,
            _apply(node.left, node.tag), _apply(node.right, node.tag))


def _balance(x: Fraction, m: Fraction, b: Fraction,
             left: Optional[_Node], right: Optional[_Node]) -> _Node:
    hl, hr = _height(left), _height(right)
    if hl > hr + 1:
        assert left is not None
        lx, lm, lb, ll, lr = _expose(left)
        if _height(ll) >= _height(lr):
            return _make(lx, lm, lb, ll, _make(x, m, b, lr, right))
        assert lr is not None
        rx, rm, rb, rl, rr = _expose(lr)
        return _make(rx, rm, rb,
                     _make(lx, lm, lb, ll, rl),
                     _make(x, m, b, rr, right))
    if hr > hl + 1:
        assert right is not None
        rx, rm, rb, rl, rr = _expose(right)
        if _height(rr) >= _height(rl):
            return _make(rx, rm, rb, _make(x, m, b, left, rl), rr)
        assert rl is not None
        lx, lm, lb, ll, lr = _expose(rl)
        return _make(lx, lm, lb,
                     _make(x, m, b, left, ll),
                     _make(rx, rm, rb, lr, rr))
    return _make(x, m, b, left, right)


def _join(left: Optional[_Node], record: Record,
          right: Optional[_Node]) -> _Node:
    """AVL join; every left key precedes record, and record precedes right."""
    x, m, b = record
    if _height(left) > _height(right) + 1:
        assert left is not None
        lx, lm, lb, ll, lr = _expose(left)
        return _balance(lx, lm, lb, ll, _join(lr, record, right))
    if _height(right) > _height(left) + 1:
        assert right is not None
        rx, rm, rb, rl, rr = _expose(right)
        return _balance(rx, rm, rb, _join(left, record, rl), rr)
    return _make(x, m, b, left, right)


def _split(node: Optional[_Node], x: Fraction, *, equal_left: bool = False
           ) -> tuple[Optional[_Node], Optional[_Node]]:
    """Return (<x, >=x), or (<=x, >x) when equal_left is true."""
    if node is None:
        return None, None
    nx, nm, nb, left, right = _expose(node)
    if nx < x or (equal_left and nx == x):
        rl, rr = _split(right, x, equal_left=equal_left)
        return _join(left, (nx, nm, nb), rl), rr
    ll, lr = _split(left, x, equal_left=equal_left)
    return ll, _join(lr, (nx, nm, nb), right)


def _pop_min(node: _Node) -> tuple[Record, Optional[_Node]]:
    x, m, b, left, right = _expose(node)
    if left is None:
        return (x, m, b), right
    record, new_left = _pop_min(left)
    return record, _balance(x, m, b, new_left, right)


def _concat(left: Optional[_Node], right: Optional[_Node]) -> Optional[_Node]:
    if left is None:
        return right
    if right is None:
        return left
    record, remainder = _pop_min(right)
    return _join(left, record, remainder)


def _build(records: list[Record], lo: int, hi: int) -> Optional[_Node]:
    if lo == hi:
        return None
    mid = (lo + hi) // 2
    x, m, b = records[mid]
    return _make(x, m, b, _build(records, lo, mid),
                 _build(records, mid + 1, hi))


@dataclass(frozen=True, slots=True)
class Profile:
    """An immutable, continuous, piecewise-affine function on the real line.

    Every breakpoint belongs to its right-hand affine piece.  Continuity makes
    this convention irrelevant for ``eval`` but important for ``line_at``.
    Equal adjacent lines are omitted, so ``node_count`` counts genuine knots.
    """

    _left_m: Fraction
    _left_b: Fraction
    _root: Optional[_Node]

    @classmethod
    def linear(cls, m: object = 0, b: object = 0) -> Profile:
        return cls(_q(m), _q(b), None)

    @classmethod
    def from_pieces(cls, left_m: object, left_b: object,
                    pieces: Iterable[tuple[object, object, object]]) -> Profile:
        """Build in linear time from nondecreasing (key, right_m, right_b).

        At repeated keys the last record wins.  Redundant equal lines are
        discarded.  Discontinuities and decreasing keys raise ``ValueError``.
        """
        lm, lb = _q(left_m), _q(left_b)
        records: list[Record] = []
        for xx, mm, bb in pieces:
            rec = (_q(xx), _q(mm), _q(bb))
            if records and rec[0] < records[-1][0]:
                raise ValueError("breakpoints must be supplied in sorted order")
            if records and rec[0] == records[-1][0]:
                records[-1] = rec
            else:
                records.append(rec)
        clean: list[Record] = []
        prev_m, prev_b = lm, lb
        for x, m, b in records:
            if prev_m * x + prev_b != m * x + b:
                raise ValueError("piecewise-affine profile must be continuous")
            if (m, b) != (prev_m, prev_b):
                clean.append((x, m, b))
                prev_m, prev_b = m, b
        return cls(lm, lb, _build(clean, 0, len(clean)))

    @property
    def node_count(self) -> int:
        return _size(self._root)

    def _line_search(self, x: Fraction, *, inclusive: bool) -> Line:
        answer = (self._left_m, self._left_b)
        node, carry = self._root, _IDENTITY
        while node is not None:
            _COUNTERS["node_visits"] += 1
            a, beta, _g, _d = carry
            key = (node.x - beta) / a
            goes_right = key < x or (inclusive and key == x)
            if goes_right:
                answer = _line_transform(node.m, node.b, carry)
            carry = _compose(node.tag, carry)
            node = node.right if goes_right else node.left
        return answer

    def line_at(self, x: object) -> Line:
        """Return the affine piece at x, choosing the right line at a knot."""
        return self._line_search(_q(x), inclusive=True)

    def line_before(self, x: object) -> Line:
        """Return the affine piece immediately to the left of x."""
        return self._line_search(_q(x), inclusive=False)

    def eval(self, x: object) -> Fraction:
        xx = _q(x)
        m, b = self._line_search(xx, inclusive=True)
        return m * xx + b

    def transform(self, alpha: object, beta: object,
                  gamma: object = 0, delta: object = 0) -> Profile:
        """Return F(alpha*x+beta)+gamma*x+delta in O(1) arithmetic work.

        alpha must be strictly positive.  This method allocates at most one
        breakpoint-tree node, independent of the number of knots.
        """
        tag = (_q(alpha), _q(beta), _q(gamma), _q(delta))
        if tag[0] <= 0:
            raise ValueError("profile argument scale must be strictly positive")
        if tag == _IDENTITY:
            return self
        m, b = _line_transform(self._left_m, self._left_b, tag)
        return Profile(m, b, _apply(self._root, tag))

    def add_constant(self, c: object) -> Profile:
        return self.transform(_ONE, _ZERO, _ZERO, c)

    def splice(self, lo: object, hi: object, middle: Profile, *,
               left_add: object = 0, right_add: object = 0) -> Profile:
        """Replace [lo,hi) by middle, retaining and translating self's tails.

        The result is self(x)+left_add for x<lo, middle(x) for lo<=x<hi,
        and self(x)+right_add for x>=hi.  lo and hi must be finite with lo<hi.
        Endpoint continuity is checked exactly.  The time and new-node count
        are O(log(self.node_count+2)+log(middle.node_count+2)); discarded
        interior subtrees are not traversed.  Storage reclamation is separate.
        """
        low, high = _q(lo), _q(hi)
        if low >= high:
            raise ValueError("splice requires finite endpoints with lo < hi")
        ladd, radd = _q(left_add), _q(right_add)

        lm, lb = self.line_before(low)
        left_line = (lm, lb + ladd)
        middle_low = middle.line_at(low)
        middle_high = middle.line_before(high)
        rm, rb = self.line_at(high)
        right_line = (rm, rb + radd)
        if (left_line[0] * low + left_line[1]
                != middle_low[0] * low + middle_low[1]):
            raise ValueError("splice is discontinuous at its left endpoint")
        if (middle_high[0] * high + middle_high[1]
                != right_line[0] * high + right_line[1]):
            raise ValueError("splice is discontinuous at its right endpoint")

        left, rest = _split(self._root, low)
        _discarded, right = _split(rest, high, equal_left=True)
        _discarded, mid_rest = _split(middle._root, low, equal_left=True)
        mid, _discarded = _split(mid_rest, high)
        left = _apply(left, (_ONE, _ZERO, _ZERO, ladd))
        right = _apply(right, (_ONE, _ZERO, _ZERO, radd))

        if left_line == middle_low:
            combined = _concat(left, mid)
        else:
            combined = _join(left, (low, *middle_low), mid)
        if middle_high == right_line:
            combined = _concat(combined, right)
        else:
            combined = _join(combined, (high, *right_line), right)
        return Profile(self._left_m, self._left_b + ladd, combined)

    def breakpoints(self) -> list[Record]:
        """Return all (key,right_slope,right_intercept); diagnostic O(n)."""
        result: list[Record] = []

        def visit(node: Optional[_Node], carry: Tag) -> None:
            if node is None:
                return
            _COUNTERS["node_visits"] += 1
            child_carry = _compose(node.tag, carry)
            visit(node.left, child_carry)
            a, beta, _g, _d = carry
            m, b = _line_transform(node.m, node.b, carry)
            result.append(((node.x - beta) / a, m, b))
            visit(node.right, child_carry)

        visit(self._root, _IDENTITY)
        return result

    def assert_valid(self) -> None:
        """Check AVL/cache/order/continuity/canonical-form invariants, O(n)."""
        previous: Optional[Fraction] = None
        previous_line = (self._left_m, self._left_b)

        def visit(node: Optional[_Node], carry: Tag) -> tuple[int, int]:
            nonlocal previous, previous_line
            if node is None:
                return 0, 0
            _COUNTERS["node_visits"] += 1
            assert node.tag[0] > 0, "nonpositive lazy argument scale"
            child_carry = _compose(node.tag, carry)
            lh, ls = visit(node.left, child_carry)
            a, beta, _g, _d = carry
            x = (node.x - beta) / a
            line = _line_transform(node.m, node.b, carry)
            assert previous is None or previous < x, "keys not strictly sorted"
            assert line != previous_line, "redundant breakpoint"
            assert (previous_line[0] * x + previous_line[1]
                    == line[0] * x + line[1]), "discontinuous profile"
            previous, previous_line = x, line
            rh, rs = visit(node.right, child_carry)
            assert abs(lh - rh) <= 1, "AVL balance violated"
            assert node.height == 1 + max(lh, rh), "incorrect height"
            assert node.size == 1 + ls + rs, "incorrect logical node count"
            return node.height, node.size

        visit(self._root, _IDENTITY)
