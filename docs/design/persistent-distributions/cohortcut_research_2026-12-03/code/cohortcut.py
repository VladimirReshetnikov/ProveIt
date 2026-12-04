"""CohortCut: immutable bottom-k maintenance under interval affine actions.

This readable reference implements exchange repair, with worst-case structural
work O((q + K) log(n+1)) for q interval actions and K changed selected IDs in
each direction.  It does NOT implement the paper's faster heap-selection
backend.  Integer/Fraction inputs use exact arithmetic; finite input floats
are interpreted as their exact binary rational values.  Enumerating the selected IDs visits their tree
frontier, O(1 + k log(1+n/k)), rather than promising O(k) in every case.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import isfinite
from random import Random
from typing import Any, Iterable, Iterator, Optional

Priority = tuple[Any, int]


@dataclass(slots=True)
class Stats:
    """Optional cumulative observer; never part of a version's semantics."""

    visits: int = 0
    allocations: int = 0
    exchanges: int = 0


@dataclass(frozen=True, slots=True)
class _Node:
    lo: int
    hi: int
    left: Optional[_Node]
    right: Optional[_Node]
    count: int
    max_s: Optional[Priority]
    min_u: Optional[Priority]
    mul: Any = 1
    add: Any = 0


def _visit(stats: Optional[Stats]) -> None:
    if stats is not None:
        stats.visits += 1


def _node(stats: Optional[Stats], *args: Any) -> _Node:
    if stats is not None:
        stats.allocations += 1
    return _Node(*args)


def _extreme(a: Optional[Priority], b: Optional[Priority], maximum: bool):
    if a is None:
        return b
    if b is None:
        return a
    return max(a, b) if maximum else min(a, b)


def _join(left: _Node, right: _Node, stats: Optional[Stats]) -> _Node:
    return _node(stats, left.lo, right.hi, left, right,
                 left.count + right.count,
                 _extreme(left.max_s, right.max_s, True),
                 _extreme(left.min_u, right.min_u, False))


def _leaf(i: int, value: Any, selected: bool, stats: Optional[Stats]) -> _Node:
    p = (value, i)
    return _node(stats, i, i + 1, None, None, int(selected),
                 p if selected else None, None if selected else p)


def _apply(t: _Node, a: Any, b: Any, stats: Optional[Stats]) -> _Node:
    if a == 1 and b == 0:
        return t
    def act(p):
        return None if p is None else (a * p[0] + b, p[1])
    # Extrema already include this node's own tag; children do not.
    mul, add = (1, 0) if t.left is None else (a * t.mul, a * t.add + b)
    return _node(stats, t.lo, t.hi, t.left, t.right, t.count,
                 act(t.max_s), act(t.min_u), mul, add)


def _children(t: _Node, stats: Optional[Stats]) -> tuple[_Node, _Node]:
    assert t.left is not None and t.right is not None
    return (_apply(t.left, t.mul, t.add, stats),
            _apply(t.right, t.mul, t.add, stats))


def _range(t: _Node, lo: int, hi: int, a: Any, b: Any,
           stats: Optional[Stats]) -> _Node:
    _visit(stats)
    if hi <= t.lo or t.hi <= lo:
        return t
    if lo <= t.lo and t.hi <= hi:
        return _apply(t, a, b, stats)
    left, right = _children(t, stats)
    return _join(_range(left, lo, hi, a, b, stats),
                 _range(right, lo, hi, a, b, stats), stats)


def _edit(t: _Node, i: int, value: Any, selected: Optional[bool],
          replace_value: bool, stats: Optional[Stats]) -> _Node:
    _visit(stats)
    if t.left is None:
        old = t.max_s if t.count else t.min_u
        assert old is not None
        return _leaf(i, value if replace_value else old[0],
                     bool(t.count) if selected is None else selected, stats)
    left, right = _children(t, stats)
    if i < left.hi:
        left = _edit(left, i, value, selected, replace_value, stats)
    else:
        right = _edit(right, i, value, selected, replace_value, stats)
    return _join(left, right, stats)


def _repair(t: Optional[_Node], stats: Optional[Stats]):
    entered, left = [], []
    while (t is not None and t.max_s is not None and t.min_u is not None
           and t.min_u < t.max_s):
        leaving, entering = t.max_s[1], t.min_u[1]
        t = _edit(t, leaving, None, False, False, stats)
        t = _edit(t, entering, None, True, False, stats)
        left.append(leaving)
        entered.append(entering)
        if stats is not None:
            stats.exchanges += 1
    return t, tuple(entered), tuple(left)


def _finite(x: Any) -> None:
    if isinstance(x, float) and not isfinite(x):
        raise ValueError("scores and coefficients must be finite")


def _exact(x: Any) -> Any:
    """Freeze the represented value before any arithmetic can round it."""
    _finite(x)
    return Fraction.from_float(x) if isinstance(x, float) else x


def _positive(x: Any) -> None:
    _finite(x)
    if not x > 0:
        raise ValueError("multiplier or weight must be strictly positive")


def _select(items: list[Priority], rank: int) -> Priority:
    """Deterministic linear selection; only groups of at most five are sorted."""
    if len(items) <= 5:
        return sorted(items)[rank]
    medians = []
    for start in range(0, len(items), 5):
        group = sorted(items[start:start + 5])
        medians.append(group[len(group) // 2])
    pivot = _select(medians, len(medians) // 2)
    lower, upper = [], []
    for item in items:
        if item < pivot:
            lower.append(item)
        elif pivot < item:
            upper.append(item)
    if rank < len(lower):
        return _select(lower, rank)
    if rank == len(lower):
        return pivot
    return _select(upper, rank - len(lower) - 1)


@dataclass(frozen=True, slots=True)
class Change:
    version: CohortCut
    entered: tuple[int, ...]
    left: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class CohortCut:
    """Use from_scores to construct a valid immutable version.

    All intervals are half-open.  Equal scores favor the smaller record ID.
    Change IDs are in exchange order, not necessarily key or score order.
    """

    _root: Optional[_Node]
    n: int
    k: int

    @classmethod
    def from_scores(cls, scores: Iterable[Any], k: int,
                    stats: Optional[Stats] = None) -> CohortCut:
        values = tuple(_exact(x) for x in scores)
        n = len(values)
        cls._check_k(k, n)
        for x in values:
            _finite(x)
        cutoff = _select([(v, i) for i, v in enumerate(values)], k - 1) if 0 < k < n else None
        def build(lo, hi):
            _visit(stats)
            if hi - lo == 1:
                selected = k == n or (cutoff is not None and (values[lo], lo) <= cutoff)
                return _leaf(lo, values[lo], selected, stats)
            mid = (lo + hi) // 2
            return _join(build(lo, mid), build(mid, hi), stats)
        return cls(build(0, n) if n else None, n, k)

    @staticmethod
    def _check_k(k: int, n: int) -> None:
        if not isinstance(k, int) or not 0 <= k <= n:
            raise ValueError("k must be an integer in [0,n]")

    def _bounds(self, lo: int, hi: int) -> None:
        if (not isinstance(lo, int) or not isinstance(hi, int)
                or not 0 <= lo <= hi <= self.n):
            raise ValueError("interval must satisfy 0 <= lo <= hi <= n")

    def _index(self, i: int) -> None:
        if not isinstance(i, int) or not 0 <= i < self.n:
            raise IndexError("record ID out of bounds")

    def _finish(self, root, entered=(), left=(), k=None) -> Change:
        k = self.k if k is None else k
        version = self if root is self._root and k == self.k else CohortCut(root, self.n, k)
        return Change(version, tuple(entered), tuple(left))

    @property
    def threshold(self) -> Optional[Priority]:
        return None if self._root is None else self._root.max_s

    @property
    def next_priority(self) -> Optional[Priority]:
        return None if self._root is None else self._root.min_u

    def fork(self) -> CohortCut:
        return self

    def affine(self, lo: int, hi: int, a: Any, b: Any = 0,
               stats: Optional[Stats] = None) -> Change:
        return self.batch_affine(((lo, hi, a, b),), stats)

    def batch_affine(self, actions: Iterable[tuple[int, int, Any, Any]],
                     stats: Optional[Stats] = None) -> Change:
        """Apply all actions in order, then repair once; report the net change."""
        validated = []
        for lo, hi, a, b in tuple(actions):
            self._bounds(lo, hi)
            a, b = _exact(a), _exact(b)
            _positive(a)
            validated.append((lo, hi, a, b))
        root = self._root
        for lo, hi, a, b in validated:
            if root is not None and lo < hi and (a != 1 or b != 0):
                root = _range(root, lo, hi, a, b, stats)
        root, entered, left = _repair(root, stats)
        return self._finish(root, entered, left)

    def set_score(self, i: int, value: Any,
                  stats: Optional[Stats] = None) -> Change:
        self._index(i)
        value = _exact(value)
        if self.score(i, stats) == value:
            return Change(self, (), ())
        assert self._root is not None
        root = _edit(self._root, i, value, None, True, stats)
        root, entered, left = _repair(root, stats)
        return self._finish(root, entered, left)

    def resize(self, k: int, stats: Optional[Stats] = None) -> Change:
        self._check_k(k, self.n)
        root, entered, left = self._root, [], []
        for _ in range(abs(k - self.k)):
            assert root is not None
            p = root.min_u if k > self.k else root.max_s
            assert p is not None
            root = _edit(root, p[1], None, k > self.k, False, stats)
            (entered if k > self.k else left).append(p[1])
        return self._finish(root, entered, left, k)

    def score(self, i: int, stats: Optional[Stats] = None) -> Any:
        self._index(i)
        t, a, b = self._root, 1, 0
        assert t is not None
        while True:
            _visit(stats)
            if t.left is None:
                p = t.max_s if t.count else t.min_u
                assert p is not None
                return a * p[0] + b
            a, b = a * t.mul, a * t.add + b
            t = t.left if i < t.left.hi else t.right
            assert t is not None

    def is_selected(self, i: int, stats: Optional[Stats] = None) -> bool:
        self._index(i)
        t = self._root
        assert t is not None
        while True:
            _visit(stats)
            if t.left is None:
                return bool(t.count)
            t = t.left if i < t.left.hi else t.right
            assert t is not None

    def count_selected(self, lo: int, hi: int,
                       stats: Optional[Stats] = None) -> int:
        self._bounds(lo, hi)
        def count(t):
            if t is None:
                return 0
            _visit(stats)
            if hi <= t.lo or t.hi <= lo:
                return 0
            if lo <= t.lo and t.hi <= hi:
                return t.count
            return count(t.left) + count(t.right)
        return count(self._root)

    def iter_selected(self, stats: Optional[Stats] = None) -> Iterator[int]:
        def walk(t):
            if t is None:
                return
            _visit(stats)
            if t.count == 0:
                return
            if t.count == t.hi - t.lo:
                yield from range(t.lo, t.hi)
            else:
                yield from walk(t.left)
                yield from walk(t.right)
        yield from walk(self._root)

    def select_selected(self, rank: int, stats: Optional[Stats] = None) -> int:
        """Record ID of the zero-based rank-th selected item in key order."""
        if not isinstance(rank, int) or not 0 <= rank < self.k:
            raise IndexError("selected rank out of bounds")
        t = self._root
        assert t is not None
        while True:
            _visit(stats)
            if t.count == t.hi - t.lo:
                return t.lo + rank
            assert t.left is not None and t.right is not None
            if rank < t.left.count:
                t = t.left
            else:
                rank -= t.left.count
                t = t.right

    def selected_ids(self, stats: Optional[Stats] = None) -> tuple[int, ...]:
        return tuple(self.iter_selected(stats))


def _quotient(a: Any, b: Any) -> Any:
    return Fraction(_exact(a)) / Fraction(_exact(b))


@dataclass(frozen=True, slots=True)
class ReservoirChange:
    version: CohortReservoir
    entered: tuple[int, ...]
    left: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class CohortReservoir:
    """Fixed-clock sampling facade; explicit clocks permit exact rational tests.

    Omitting clocks generates pseudorandom Exp(1) floats and immediately freezes
    their exact binary rational values.  Their law approximates ideal continuous
    exponentials; all subsequent priority maintenance is exact.  Ideal PPSWOR
    marginals require exogenous weights/version selection.
    """

    cut: CohortCut
    clocks: tuple[Any, ...]

    @classmethod
    def from_weights(cls, weights: Iterable[Any], k: int,
                     clocks: Optional[Iterable[Any]] = None, seed: Any = None,
                     stats: Optional[Stats] = None) -> CohortReservoir:
        weights = tuple(_exact(w) for w in weights)
        for w in weights:
            _positive(w)
        if clocks is None:
            rng = Random(seed)
            generated = []
            for _ in weights:
                e = rng.expovariate(1.0)
                while e == 0:
                    e = rng.expovariate(1.0)
                generated.append(_exact(e))
            clocks = tuple(generated)
        else:
            clocks = tuple(_exact(e) for e in clocks)
        if len(clocks) != len(weights):
            raise ValueError("one positive clock is required per record")
        for e in clocks:
            _positive(e)
        cut = CohortCut.from_scores((_quotient(e, w) for e, w in zip(clocks, weights)), k, stats)
        return cls(cut, clocks)

    @property
    def n(self) -> int:
        return self.cut.n

    @property
    def k(self) -> int:
        return self.cut.k

    def fork(self) -> CohortReservoir:
        return self

    def _wrap(self, change: Change) -> ReservoirChange:
        version = self if change.version is self.cut else CohortReservoir(change.version, self.clocks)
        return ReservoirChange(version, change.entered, change.left)

    def scale(self, lo: int, hi: int, c: Any,
              stats: Optional[Stats] = None) -> ReservoirChange:
        return self.scale_batch(((lo, hi, c),), stats)

    def scale_batch(self, actions: Iterable[tuple[int, int, Any]],
                    stats: Optional[Stats] = None) -> ReservoirChange:
        actions = tuple((lo, hi, _exact(c)) for lo, hi, c in actions)
        for _, _, c in actions:
            _positive(c)
        return self._wrap(self.cut.batch_affine(
            ((lo, hi, _quotient(1, c), 0) for lo, hi, c in actions), stats))

    def set_weight(self, i: int, weight: Any,
                   stats: Optional[Stats] = None) -> ReservoirChange:
        self.cut._index(i)
        weight = _exact(weight)
        _positive(weight)
        return self._wrap(self.cut.set_score(i, _quotient(self.clocks[i], weight), stats))

    def resize(self, k: int, stats: Optional[Stats] = None) -> ReservoirChange:
        return self._wrap(self.cut.resize(k, stats))

    def weight(self, i: int, stats: Optional[Stats] = None) -> Any:
        return _quotient(self.clocks[i], self.cut.score(i, stats))

    def sample_ids(self, stats: Optional[Stats] = None) -> tuple[int, ...]:
        return self.cut.selected_ids(stats)

