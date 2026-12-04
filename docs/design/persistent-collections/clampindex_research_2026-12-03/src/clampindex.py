"""ClampIndex: a fully persistent array with global clipped affine actions.

This is an executable research reference, not a production collection.  Values
and action parameters are exact ``int`` or ``fractions.Fraction`` objects;
floating-point inputs are deliberately rejected.  Complexity counts ordered
field operations, not bit operations on unbounded numerators and denominators.

All positional ranges are half open.  Quantile ranks are zero based.
The fixed positional tree stores a persistent counted AVL histogram at every
node.  A point assignment changes every ancestor histogram by deleting its old
value and inserting its new value; histograms are never merged during updates.
Global x -> min(hi, max(lo, a*x+b)), a >= 0, actions cut off at most two tails
of an ordered histogram, coalesce their masses, and use a positive affine tag.

Worst-case arithmetic-operation bounds, n = array length:
  build O(n log(n+2)) time and words;
  global action O(log(n+2)) time and fresh words;
  point assignment O(log^2(n+2)) time and fresh words;
  point access, global quantile, sum of k smallest O(log(n+2));
  positional range moments or threshold count O(log^2(n+2));
  positional range quantile O(log^3(n+2));
  global count, sum, and sum of squares O(1).
All old versions remain valid.  No amortization over a version path is used.

Optional ``stats=Stats()`` arguments collect structural operation counts.
Histogram visits count primitive root inspections, including tag applications;
allocations count actual newly constructed immutable nodes.  Validation and
iteration are diagnostic operations and have no sublinear complexity promise.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Iterator, Optional, Union

Number = Union[int, Fraction]
Moments = tuple[int, Number, Number]


def _check_number(x: Number) -> None:
    if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
        raise TypeError("values and action parameters must be int or Fraction")


def _check_integer(x: int) -> None:
    if isinstance(x, bool) or not isinstance(x, int):
        raise TypeError("positions, ranks, and counts must be integers")


@dataclass(slots=True)
class Stats:
    hist_visits: int = 0
    hist_allocations: int = 0
    outer_visits: int = 0
    outer_allocations: int = 0

    def as_dict(self) -> dict[str, int]:
        return {
            "hist_visits": self.hist_visits,
            "hist_allocations": self.hist_allocations,
            "outer_visits": self.outer_visits,
            "outer_allocations": self.outer_allocations,
        }

    def reset(self) -> None:
        self.hist_visits = self.hist_allocations = 0
        self.outer_visits = self.outer_allocations = 0


@dataclass(frozen=True, slots=True)
class Action:
    """The nondecreasing map x -> clip(a*x+b, lo, hi).

    ``None`` is the corresponding infinite endpoint.  Actions with zero slope
    or equal finite endpoints are canonicalized to constant maps.
    ``f.compose(g)`` means f after g.
    """

    a: Number = 1
    b: Number = 0
    lo: Optional[Number] = None
    hi: Optional[Number] = None

    def __post_init__(self) -> None:
        _check_number(self.a)
        _check_number(self.b)
        if self.lo is not None:
            _check_number(self.lo)
        if self.hi is not None:
            _check_number(self.hi)
        if self.a < 0:
            raise ValueError("the slope must be nonnegative")
        if self.lo is not None and self.hi is not None and self.lo > self.hi:
            raise ValueError("lo must not exceed hi")
        if self.a == 0 or (self.lo is not None and self.lo == self.hi):
            value = self.b if self.a == 0 else self.lo
            if self.lo is not None:
                value = max(value, self.lo)
            if self.hi is not None:
                value = min(value, self.hi)
            object.__setattr__(self, "a", 0)
            object.__setattr__(self, "b", value)
            object.__setattr__(self, "lo", None)
            object.__setattr__(self, "hi", None)

    @property
    def is_identity(self) -> bool:
        return self.a == 1 and self.b == 0 and self.lo is None and self.hi is None

    def __call__(self, x: Number) -> Number:
        y = self.a * x + self.b
        if self.lo is not None:
            y = max(self.lo, y)
        if self.hi is not None:
            y = min(self.hi, y)
        return y

    def compose(self, inner: Action) -> Action:
        if self.is_identity:
            return inner
        if inner.is_identity:
            return self
        if self.a == 0:
            return self
        if inner.a == 0:
            return Action(0, self(inner.b))
        lo = self.lo if inner.lo is None else self(inner.lo)
        hi = self.hi if inner.hi is None else self(inner.hi)
        return Action(self.a * inner.a, self.a * inner.b + self.b, lo, hi)


IDENTITY = Action()


@dataclass(frozen=True, slots=True)
class _Hist:
    key: Number
    multiplicity: int
    left: Optional[_Hist]
    right: Optional[_Hist]
    height: int
    distinct: int
    total: int
    sum: Number
    sum2: Number
    minimum: Number
    maximum: Number
    # The key and cached summaries already include this tag.  Children do not.
    mul: Number = 1
    add: Number = 0


def _height(h: Optional[_Hist]) -> int:
    return 0 if h is None else h.height


def _mass(h: Optional[_Hist]) -> int:
    return 0 if h is None else h.total


def _h_make(key: Number, count: int, left: Optional[_Hist],
            right: Optional[_Hist], stats: Optional[Stats]) -> _Hist:
    assert count > 0
    if stats is not None:
        stats.hist_allocations += 1
    return _Hist(
        key, count, left, right, 1 + max(_height(left), _height(right)),
        1 + (0 if left is None else left.distinct)
        + (0 if right is None else right.distinct),
        count + _mass(left) + _mass(right),
        count * key + (0 if left is None else left.sum)
        + (0 if right is None else right.sum),
        count * key * key + (0 if left is None else left.sum2)
        + (0 if right is None else right.sum2),
        key if left is None else left.minimum,
        key if right is None else right.maximum,
    )


def _h_affine(h: Optional[_Hist], a: Number, b: Number,
              stats: Optional[Stats]) -> Optional[_Hist]:
    if h is None or (a == 1 and b == 0):
        return h
    if stats is not None:
        stats.hist_visits += 1
    if a == 0:
        return _h_make(b, h.total, None, None, stats)
    assert a > 0
    if stats is not None:
        stats.hist_allocations += 1
    return _Hist(
        a * h.key + b, h.multiplicity, h.left, h.right,
        h.height, h.distinct, h.total,
        a * h.sum + b * h.total,
        a * a * h.sum2 + 2 * a * b * h.sum + b * b * h.total,
        a * h.minimum + b, a * h.maximum + b,
        a * h.mul, a * h.add + b,
    )


def _h_children(h: _Hist, stats: Optional[Stats]) -> tuple[Optional[_Hist], Optional[_Hist]]:
    return (_h_affine(h.left, h.mul, h.add, stats),
            _h_affine(h.right, h.mul, h.add, stats))


def _h_balance(key: Number, count: int, left: Optional[_Hist],
               right: Optional[_Hist], stats: Optional[Stats]) -> _Hist:
    if _height(left) > _height(right) + 1:
        assert left is not None
        if stats is not None:
            stats.hist_visits += 1
        ll, lr = _h_children(left, stats)
        if _height(ll) >= _height(lr):
            return _h_make(left.key, left.multiplicity, ll,
                           _h_make(key, count, lr, right, stats), stats)
        assert lr is not None
        lrl, lrr = _h_children(lr, stats)
        return _h_make(lr.key, lr.multiplicity,
                       _h_make(left.key, left.multiplicity, ll, lrl, stats),
                       _h_make(key, count, lrr, right, stats), stats)
    if _height(right) > _height(left) + 1:
        assert right is not None
        if stats is not None:
            stats.hist_visits += 1
        rl, rr = _h_children(right, stats)
        if _height(rr) >= _height(rl):
            return _h_make(right.key, right.multiplicity,
                           _h_make(key, count, left, rl, stats), rr, stats)
        assert rl is not None
        rll, rlr = _h_children(rl, stats)
        return _h_make(rl.key, rl.multiplicity,
                       _h_make(key, count, left, rll, stats),
                       _h_make(right.key, right.multiplicity, rlr, rr, stats), stats)
    return _h_make(key, count, left, right, stats)


def _h_join(left: Optional[_Hist], key: Number, count: int,
            right: Optional[_Hist], stats: Optional[Stats]) -> _Hist:
    """Join strictly separated AVL trees around a positive-count key."""
    if _height(left) > _height(right) + 1:
        assert left is not None
        if stats is not None:
            stats.hist_visits += 1
        ll, lr = _h_children(left, stats)
        return _h_balance(left.key, left.multiplicity, ll,
                          _h_join(lr, key, count, right, stats), stats)
    if _height(right) > _height(left) + 1:
        assert right is not None
        if stats is not None:
            stats.hist_visits += 1
        rl, rr = _h_children(right, stats)
        return _h_balance(right.key, right.multiplicity,
                          _h_join(left, key, count, rl, stats), rr, stats)
    return _h_make(key, count, left, right, stats)


def _h_pop_min(h: _Hist, stats: Optional[Stats]) -> tuple[Number, int, Optional[_Hist]]:
    if stats is not None:
        stats.hist_visits += 1
    left, right = _h_children(h, stats)
    if left is None:
        return h.key, h.multiplicity, right
    key, count, rest = _h_pop_min(left, stats)
    return key, count, _h_balance(h.key, h.multiplicity, rest, right, stats)


def _h_concat(left: Optional[_Hist], right: Optional[_Hist],
              stats: Optional[Stats]) -> Optional[_Hist]:
    if left is None:
        return right
    if right is None:
        return left
    key, count, rest = _h_pop_min(right, stats)
    return _h_join(left, key, count, rest, stats)


def _h_split(h: Optional[_Hist], threshold: Number, inclusive: bool,
             stats: Optional[Stats]) -> tuple[Optional[_Hist], Optional[_Hist]]:
    """Return (keys <= threshold, keys > threshold), or (<, >=)."""
    if h is None:
        return None, None
    if stats is not None:
        stats.hist_visits += 1
    left, right = _h_children(h, stats)
    below = h.key <= threshold if inclusive else h.key < threshold
    if below:
        rlow, rhigh = _h_split(right, threshold, inclusive, stats)
        return _h_join(left, h.key, h.multiplicity, rlow, stats), rhigh
    llow, lhigh = _h_split(left, threshold, inclusive, stats)
    return llow, _h_join(lhigh, h.key, h.multiplicity, right, stats)


def _h_change(h: Optional[_Hist], key: Number, delta: int,
              stats: Optional[Stats]) -> Optional[_Hist]:
    if h is None:
        if delta <= 0:
            raise AssertionError("attempt to remove an absent histogram key")
        return _h_make(key, delta, None, None, stats)
    if stats is not None:
        stats.hist_visits += 1
    left, right = _h_children(h, stats)
    if key < h.key:
        return _h_balance(h.key, h.multiplicity,
                          _h_change(left, key, delta, stats), right, stats)
    if key > h.key:
        return _h_balance(h.key, h.multiplicity, left,
                          _h_change(right, key, delta, stats), stats)
    count = h.multiplicity + delta
    if count < 0:
        raise AssertionError("negative histogram multiplicity")
    return (_h_concat(left, right, stats) if count == 0
            else _h_make(key, count, left, right, stats))


def _h_action(h: _Hist, action: Action, stats: Optional[Stats]) -> _Hist:
    if action.is_identity:
        return h
    if action.a == 0:
        return _h_make(action.b, h.total, None, None, stats)
    result = _h_affine(h, action.a, action.b, stats)
    assert result is not None
    if action.lo is not None and result.minimum < action.lo:
        if result.maximum <= action.lo:
            result = _h_make(action.lo, result.total, None, None, stats)
        else:
            low, high = _h_split(result, action.lo, True, stats)
            assert low is not None
            result = _h_join(None, action.lo, low.total, high, stats)
    if action.hi is not None and result.maximum > action.hi:
        if result.minimum >= action.hi:
            result = _h_make(action.hi, result.total, None, None, stats)
        else:
            low, high = _h_split(result, action.hi, False, stats)
            assert high is not None
            result = _h_join(low, action.hi, high.total, None, stats)
    return result


def _affine_moments(m: Moments, a: Number, b: Number) -> Moments:
    n, s, q = m
    return n, a * s + b * n, a * a * q + 2 * a * b * s + b * b * n


def _m_add(a: Moments, b: Moments) -> Moments:
    return a[0] + b[0], a[1] + b[1], a[2] + b[2]


def _m_sub(a: Moments, b: Moments) -> Moments:
    return a[0] - b[0], a[1] - b[1], a[2] - b[2]


def _h_all(h: Optional[_Hist], a: Number = 1, b: Number = 0) -> Moments:
    return (0, 0, 0) if h is None else _affine_moments((h.total, h.sum, h.sum2), a, b)


def _h_prefix(h: Optional[_Hist], threshold: Number, stats: Optional[Stats],
              a: Number = 1, b: Number = 0) -> Moments:
    """Moments of keys <= threshold under an inherited positive affine map."""
    if h is None:
        return 0, 0, 0
    if stats is not None:
        stats.hist_visits += 1
    if a * h.maximum + b <= threshold:
        return _h_all(h, a, b)
    if a * h.minimum + b > threshold:
        return 0, 0, 0
    key = a * h.key + b
    child_a, child_b = a * h.mul, a * h.add + b
    if key > threshold:
        return _h_prefix(h.left, threshold, stats, child_a, child_b)
    own = h.multiplicity, h.multiplicity * key, h.multiplicity * key * key
    return _m_add(_m_add(_h_all(h.left, child_a, child_b), own),
                  _h_prefix(h.right, threshold, stats, child_a, child_b))


def _divide(x: Number, y: Number) -> Fraction:
    return Fraction(x) / Fraction(y)


def _h_action_moments(h: _Hist, action: Action, stats: Optional[Stats]) -> Moments:
    if action.is_identity:
        return h.total, h.sum, h.sum2
    if action.a == 0:
        return h.total, h.total * action.b, h.total * action.b * action.b
    lower = ((0, 0, 0) if action.lo is None else
             _h_prefix(h, _divide(action.lo - action.b, action.a), stats))
    upper = ((h.total, h.sum, h.sum2) if action.hi is None else
             _h_prefix(h, _divide(action.hi - action.b, action.a), stats))
    result = _affine_moments(_m_sub(upper, lower), action.a, action.b)
    if action.lo is not None:
        n = lower[0]
        result = _m_add(result, (n, n * action.lo, n * action.lo * action.lo))
    if action.hi is not None:
        n = h.total - upper[0]
        result = _m_add(result, (n, n * action.hi, n * action.hi * action.hi))
    return result


def _h_count_le(h: _Hist, action: Action, threshold: Number,
                stats: Optional[Stats]) -> int:
    if action.a == 0:
        return h.total if action.b <= threshold else 0
    if action.lo is not None and threshold < action.lo:
        return 0
    if action.hi is not None and threshold >= action.hi:
        return h.total
    return _h_prefix(h, _divide(threshold - action.b, action.a), stats)[0]


def _h_select(h: _Hist, rank: int, stats: Optional[Stats]) -> Number:
    a: Number = 1
    b: Number = 0
    while True:
        if stats is not None:
            stats.hist_visits += 1
        left_mass = _mass(h.left)
        if rank < left_mass:
            a, b = a * h.mul, a * h.add + b
            assert h.left is not None
            h = h.left
        elif rank < left_mass + h.multiplicity:
            return a * h.key + b
        else:
            rank -= left_mass + h.multiplicity
            a, b = a * h.mul, a * h.add + b
            assert h.right is not None
            h = h.right


def _h_rank_moments(h: Optional[_Hist], count: int, stats: Optional[Stats],
                    a: Number = 1, b: Number = 0) -> Moments:
    if h is None or count == 0:
        return 0, 0, 0
    if stats is not None:
        stats.hist_visits += 1
    if count == h.total:
        return _h_all(h, a, b)
    child_a, child_b = a * h.mul, a * h.add + b
    left_mass = _mass(h.left)
    if count <= left_mass:
        return _h_rank_moments(h.left, count, stats, child_a, child_b)
    result = _h_all(h.left, child_a, child_b)
    count -= left_mass
    own_count = min(count, h.multiplicity)
    key = a * h.key + b
    result = _m_add(result, (own_count, own_count * key, own_count * key * key))
    return _m_add(result, _h_rank_moments(h.right, count - own_count, stats, child_a, child_b))


@dataclass(frozen=True, slots=True)
class _Outer:
    count: int
    hist: _Hist
    left: Optional[_Outer] = None
    right: Optional[_Outer] = None
    tag: Action = IDENTITY


def _o_make(count: int, hist: _Hist, left: Optional[_Outer],
            right: Optional[_Outer], tag: Action, stats: Optional[Stats]) -> _Outer:
    if stats is not None:
        stats.outer_allocations += 1
    return _Outer(count, hist, left, right, tag)


def _o_action(node: _Outer, action: Action, stats: Optional[Stats]) -> _Outer:
    if action.is_identity:
        return node
    # A function that is the identity on this subtree need not be recorded.
    if (action.a == 1 and action.b == 0
            and (action.lo is None or node.hist.minimum >= action.lo)
            and (action.hi is None or node.hist.maximum <= action.hi)):
        return node
    hist = _h_action(node.hist, action, stats)
    tag = IDENTITY if node.count == 1 else action.compose(node.tag)
    return _o_make(node.count, hist, node.left, node.right, tag, stats)


def _o_get(node: _Outer, index: int, stats: Optional[Stats]) -> Number:
    action = IDENTITY
    while node.count > 1:
        if stats is not None:
            stats.outer_visits += 1
        action = action.compose(node.tag)
        assert node.left is not None and node.right is not None
        if index < node.left.count:
            node = node.left
        else:
            index -= node.left.count
            node = node.right
    if stats is not None:
        stats.outer_visits += 1
    return action(node.hist.key)


def _o_set(node: _Outer, index: int, old: Number, new: Number,
            stats: Optional[Stats]) -> _Outer:
    if stats is not None:
        stats.outer_visits += 1
    if node.count == 1:
        return _o_make(1, _h_make(new, 1, None, None, stats), None, None, IDENTITY, stats)
    assert node.left is not None and node.right is not None
    left = _o_action(node.left, node.tag, stats)
    right = _o_action(node.right, node.tag, stats)
    if index < left.count:
        left = _o_set(left, index, old, new, stats)
    else:
        right = _o_set(right, index - left.count, old, new, stats)
    hist = _h_change(_h_change(node.hist, old, -1, stats), new, 1, stats)
    assert hist is not None
    return _o_make(node.count, hist, left, right, IDENTITY, stats)


def _o_moments(node: _Outer, lo: int, hi: int, inherited: Action,
                stats: Optional[Stats]) -> Moments:
    if stats is not None:
        stats.outer_visits += 1
    if lo == 0 and hi == node.count:
        return _h_action_moments(node.hist, inherited, stats)
    assert node.left is not None and node.right is not None
    inherited = inherited.compose(node.tag)
    boundary = node.left.count
    result: Moments = (0, 0, 0)
    if lo < boundary:
        result = _o_moments(node.left, lo, min(hi, boundary), inherited, stats)
    if hi > boundary:
        result = _m_add(result, _o_moments(node.right, max(0, lo - boundary),
                                          hi - boundary, inherited, stats))
    return result


def _o_count_le(node: _Outer, lo: int, hi: int, threshold: Number,
                 inherited: Action, stats: Optional[Stats]) -> int:
    if stats is not None:
        stats.outer_visits += 1
    if lo == 0 and hi == node.count:
        return _h_count_le(node.hist, inherited, threshold, stats)
    assert node.left is not None and node.right is not None
    inherited = inherited.compose(node.tag)
    boundary = node.left.count
    result = 0
    if lo < boundary:
        result += _o_count_le(node.left, lo, min(hi, boundary), threshold, inherited, stats)
    if hi > boundary:
        result += _o_count_le(node.right, max(0, lo - boundary), hi - boundary,
                              threshold, inherited, stats)
    return result


def _build_hist(pairs: list[tuple[Number, int]], lo: int, hi: int,
                stats: Optional[Stats]) -> Optional[_Hist]:
    if lo == hi:
        return None
    mid = (lo + hi) // 2
    key, count = pairs[mid]
    return _h_make(key, count, _build_hist(pairs, lo, mid, stats),
                   _build_hist(pairs, mid + 1, hi, stats), stats)


def _merge_pairs(a: list[tuple[Number, int]], b: list[tuple[Number, int]]) -> list[tuple[Number, int]]:
    result: list[tuple[Number, int]] = []
    i = j = 0
    while i < len(a) and j < len(b):
        if a[i][0] < b[j][0]:
            result.append(a[i]); i += 1
        elif b[j][0] < a[i][0]:
            result.append(b[j]); j += 1
        else:
            result.append((a[i][0], a[i][1] + b[j][1])); i += 1; j += 1
    result.extend(a[i:]); result.extend(b[j:])
    return result


def _build_outer(values: list[Number], lo: int, hi: int,
                  stats: Optional[Stats]) -> tuple[_Outer, list[tuple[Number, int]]]:
    if hi - lo == 1:
        hist = _h_make(values[lo], 1, None, None, stats)
        return _o_make(1, hist, None, None, IDENTITY, stats), [(values[lo], 1)]
    mid = (lo + hi) // 2
    left, lpairs = _build_outer(values, lo, mid, stats)
    right, rpairs = _build_outer(values, mid, hi, stats)
    pairs = _merge_pairs(lpairs, rpairs)
    hist = _build_hist(pairs, 0, len(pairs), stats)
    assert hist is not None
    return _o_make(hi - lo, hist, left, right, IDENTITY, stats), pairs


@dataclass(frozen=True, slots=True)
class ClampIndex:
    _root: Optional[_Outer] = None

    @classmethod
    def from_values(cls, values: Iterable[Number], *, stats: Optional[Stats] = None) -> ClampIndex:
        data = list(values)
        for x in data:
            _check_number(x)
        return cls(None if not data else _build_outer(data, 0, len(data), stats)[0])

    @property
    def count(self) -> int:
        return 0 if self._root is None else self._root.count

    def __len__(self) -> int:
        return self.count

    @property
    def total(self) -> Number:
        return 0 if self._root is None else self._root.hist.sum

    @property
    def total_sq(self) -> Number:
        return 0 if self._root is None else self._root.hist.sum2

    def transform_all(self, action: Action, *, stats: Optional[Stats] = None) -> ClampIndex:
        if not isinstance(action, Action):
            raise TypeError("action must be an Action")
        if self._root is None:
            return self
        root = _o_action(self._root, action, stats)
        return self if root is self._root else ClampIndex(root)

    def get(self, index: int, *, stats: Optional[Stats] = None) -> Number:
        _check_integer(index)
        if not 0 <= index < self.count:
            raise IndexError("index out of range")
        assert self._root is not None
        return _o_get(self._root, index, stats)

    def set(self, index: int, value: Number, *, stats: Optional[Stats] = None) -> ClampIndex:
        _check_number(value)
        old = self.get(index, stats=stats)
        if old == value:
            return self
        assert self._root is not None
        return ClampIndex(_o_set(self._root, index, old, value, stats))

    def _check_range(self, lo: int, hi: int) -> None:
        _check_integer(lo)
        _check_integer(hi)
        if not 0 <= lo <= hi <= self.count:
            raise ValueError("expected 0 <= lo <= hi <= count")

    def range_moments(self, lo: int, hi: int, *, stats: Optional[Stats] = None) -> Moments:
        """Return (number of values, sum, sum of squares) on [lo, hi)."""
        self._check_range(lo, hi)
        if lo == hi:
            return 0, 0, 0
        assert self._root is not None
        return _o_moments(self._root, lo, hi, IDENTITY, stats)

    def range_sum(self, lo: int, hi: int, *, stats: Optional[Stats] = None) -> Number:
        return self.range_moments(lo, hi, stats=stats)[1]

    def range_sum_sq(self, lo: int, hi: int, *, stats: Optional[Stats] = None) -> Number:
        return self.range_moments(lo, hi, stats=stats)[2]

    def range_count_le(self, lo: int, hi: int, threshold: Number,
                        *, stats: Optional[Stats] = None) -> int:
        self._check_range(lo, hi)
        _check_number(threshold)
        if lo == hi:
            return 0
        assert self._root is not None
        return _o_count_le(self._root, lo, hi, threshold, IDENTITY, stats)

    def quantile(self, rank: int, *, stats: Optional[Stats] = None) -> Number:
        _check_integer(rank)
        if not 0 <= rank < self.count:
            raise IndexError("quantile rank out of range")
        assert self._root is not None
        return _h_select(self._root.hist, rank, stats)

    def sum_smallest(self, count: int, *, stats: Optional[Stats] = None) -> Number:
        _check_integer(count)
        if not 0 <= count <= self.count:
            raise ValueError("expected 0 <= count <= length")
        if self._root is None:
            return 0
        return _h_rank_moments(self._root.hist, count, stats)[1]

    def range_quantile(self, lo: int, hi: int, rank: int,
                        *, stats: Optional[Stats] = None) -> Number:
        self._check_range(lo, hi)
        _check_integer(rank)
        if not 0 <= rank < hi - lo:
            raise IndexError("range quantile rank out of range")
        if lo == 0 and hi == self.count:
            return self.quantile(rank, stats=stats)
        assert self._root is not None
        hist: Optional[_Hist] = self._root.hist
        a: Number = 1
        b: Number = 0
        answer: Optional[Number] = None
        while hist is not None:
            if stats is not None:
                stats.hist_visits += 1
            key = a * hist.key + b
            count = self.range_count_le(lo, hi, key, stats=stats)
            a, b = a * hist.mul, a * hist.add + b
            if count > rank:
                answer = key
                hist = hist.left
            else:
                hist = hist.right
        assert answer is not None
        return answer

    def values(self) -> list[Number]:
        def visit(node: _Outer, inherited: Action) -> Iterator[Number]:
            if node.count == 1:
                yield inherited(node.hist.key)
            else:
                assert node.left is not None and node.right is not None
                action = inherited.compose(node.tag)
                yield from visit(node.left, action)
                yield from visit(node.right, action)
        return [] if self._root is None else list(visit(self._root, IDENTITY))

    def validate(self) -> bool:
        """Exhaustively check both trees, cached statistics, and lazy semantics.

        Intended for small/medium validation cases, not normal queries.  Raises
        AssertionError on an invariant violation and returns True otherwise.
        """
        memo: dict[int, list[tuple[Number, int]]] = {}

        def hist_check(h: Optional[_Hist]) -> list[tuple[Number, int]]:
            if h is None:
                return []
            if id(h) in memo:
                return memo[id(h)]
            assert h.multiplicity > 0 and h.mul > 0
            left = [(h.mul * x + h.add, c) for x, c in hist_check(h.left)]
            right = [(h.mul * x + h.add, c) for x, c in hist_check(h.right)]
            assert not left or left[-1][0] < h.key
            assert not right or h.key < right[0][0]
            assert abs(_height(h.left) - _height(h.right)) <= 1
            assert h.height == 1 + max(_height(h.left), _height(h.right))
            pairs = left + [(h.key, h.multiplicity)] + right
            assert h.distinct == len(pairs)
            assert h.total == sum(c for _, c in pairs)
            assert h.sum == sum(x * c for x, c in pairs)
            assert h.sum2 == sum(x * x * c for x, c in pairs)
            assert h.minimum == pairs[0][0] and h.maximum == pairs[-1][0]
            memo[id(h)] = pairs
            return pairs

        def outer_check(node: _Outer) -> list[Number]:
            pairs = hist_check(node.hist)
            if node.count == 1:
                assert node.left is None and node.right is None and node.tag.is_identity
                values = [node.hist.key]
            else:
                assert node.left is not None and node.right is not None
                assert node.left.count == node.count // 2
                assert node.right.count == node.count - node.left.count
                values = [node.tag(x) for x in outer_check(node.left) + outer_check(node.right)]
            assert len(values) == node.count
            assert sorted(Counter(values).items()) == pairs
            return values

        if self._root is not None:
            outer_check(self._root)
        return True


__all__ = ["Action", "ClampIndex", "Stats"]
