"""Persistent Monotone-Action Priority Search Queue (MonotonePSQ).

A fully persistent, branching-safe keyed priority queue mapping ordered keys
k in K to (priority p in P, value v in V), parameterized by any monoid A of
monotone non-decreasing (possibly non-invertible) priority actions f: P -> P
(e.g., affine scaling/aging alpha*p + beta with alpha >= 0, floor, cap,
two-sided clamp, or constant reset).

Asymptotic worst-case complexities (n = entries, r = evicted/matched entries):
  - find_min():                              O(1) w.c.
  - transform_all(action):                   O(1) w.c.
  - lookup(k) / upsert(k, p, v) / delete(k): O(log n) w.c.
  - delete_min():                            O(log n) w.c.
  - range_min(k1, k2):                       O(log n) w.c. (O(1) heap alloc)
  - transform_key_range(k1, k2, action):     O(log n) w.c.
  - split(k) / join_disjoint(Q1, Q2):        O(log n) w.c.
  - at_most(p_max):                          O(r log(n / r + 1) + 1) w.c.
  - extract_at_most(p_max):                  O(r log(n / r + 1) + 1) w.c.
  - extract_range_at_most(k1, k2, p_max):    O(log n + r log(n / r + 1)) w.c.

Zero external dependencies; requires Python 3.10+.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from typing import Generic, Iterable, List, Optional, Tuple, TypeVar

K = TypeVar("K")
P = TypeVar("P")
V = TypeVar("V")
A = TypeVar("A")


# ---------------------------------------------------------------------------
# Algebraic Interface: Monotone Priority Action Monoid
# ---------------------------------------------------------------------------

class MonotonePriorityAction(ABC, Generic[P, A]):
    """Monoid (A, compose, identity) of order-preserving functions f: P -> P:
      p1 <= p2  ==>  apply(a, p1) <= apply(a, p2).
    Need NOT be invertible (e.g., floor, cap, clamp, constant reset).
    """

    @abstractmethod
    def identity(self) -> A:
        """Identity action."""

    def is_identity(self, a: A) -> bool:
        return a == self.identity()

    @abstractmethod
    def compose(self, outer: A, inner: A) -> A:
        """Return action representing p -> outer(inner(p))."""

    @abstractmethod
    def apply(self, a: A, p: P) -> P:
        """Apply action a to priority p."""


class AffineClampAction(MonotonePriorityAction[float, Tuple[float, float, float, float]]):
    """Unified monotone priority action:
      f(p) = clamp(scale * p + shift, lo, hi)   with scale >= 0 and lo <= hi.

    Subsumes:
      - Aging / deadline shift:    shift(delta)     = (1, delta, -inf, +inf)
      - Non-negative rescaling:    affine(a, b)     = (a, b, -inf, +inf)
      - Floor / Cap / Clamp:       clamp(lo, hi)    = (1, 0, lo, hi)
      - Non-invertible reset:      const(c)         = (0, c, c, c)
    Closed under composition!
    """

    _INF = float("inf")
    _NINF = float("-inf")
    _ID = (1.0, 0.0, _NINF, _INF)

    def identity(self) -> Tuple[float, float, float, float]:
        return self._ID

    def is_identity(self, a: Tuple[float, float, float, float]) -> bool:
        return a[0] == 1.0 and a[1] == 0.0 and a[2] == self._NINF and a[3] == self._INF

    @staticmethod
    def shift(delta: float) -> Tuple[float, float, float, float]:
        return (1.0, delta, float("-inf"), float("inf"))

    @staticmethod
    def affine(scale: float, shift: float) -> Tuple[float, float, float, float]:
        if scale < 0.0:
            raise ValueError("Monotone affine action requires scale >= 0")
        return (scale, shift, float("-inf"), float("inf"))

    @staticmethod
    def clamp(lo: float, hi: float) -> Tuple[float, float, float, float]:
        if lo > hi:
            raise ValueError("clamp requires lo <= hi")
        return (1.0, 0.0, lo, hi)

    @staticmethod
    def const(c: float) -> Tuple[float, float, float, float]:
        return (0.0, c, c, c)

    @staticmethod
    def _cl(x: float, lo: float, hi: float) -> float:
        if x < lo:
            return lo
        if x > hi:
            return hi
        return x

    def compose(
        self,
        outer: Tuple[float, float, float, float],
        inner: Tuple[float, float, float, float],
    ) -> Tuple[float, float, float, float]:
        # outer(inner(p)) = clamp(a1 * clamp(a2*p + b2, l2, u2) + b1, l1, u1)
        # Since a1 >= 0, a1 * clamp(z, l2, u2) + b1 = clamp(a1*z + b1, a1*l2 + b1, a1*u2 + b1).
        # Then clamp(clamp(w, L, U), l1, u1) = clamp(w, clamp(L, l1, u1), clamp(U, l1, u1)).
        a1, b1, l1, u1 = outer
        a2, b2, l2, u2 = inner
        if a1 == 0.0:
            c = self._cl(b1, l1, u1)
            return (0.0, c, c, c)
        new_a = a1 * a2
        new_b = a1 * b2 + b1
        L = self._NINF if l2 == self._NINF else (a1 * l2 + b1)
        U = self._INF if u2 == self._INF else (a1 * u2 + b1)
        return (new_a, new_b, self._cl(L, l1, u1), self._cl(U, l1, u1))

    def apply(self, a: Tuple[float, float, float, float], p: float) -> float:
        scale, shift, lo, hi = a
        if scale == 0.0:
            return self._cl(shift, lo, hi)
        return self._cl(scale * p + shift, lo, hi)


# ---------------------------------------------------------------------------
# Internal Path-Copied Key-Ordered AVL Node with Monotone Priority Tag
# ---------------------------------------------------------------------------

class _Node:
    __slots__ = (
        "key", "prio", "val",
        "left", "right", "height", "size",
        "tag", "min_prio", "min_key", "min_val",
    )

    def __init__(
        self,
        key: object,
        prio: object,
        val: object,
        left: Optional[_Node],
        right: Optional[_Node],
        height: int,
        size: int,
        tag: object,
        min_prio: object,
        min_key: object,
        min_val: object,
    ) -> None:
        self.key = key
        self.prio = prio
        self.val = val
        self.left = left
        self.right = right
        self.height = height
        self.size = size
        self.tag = tag
        self.min_prio = min_prio
        self.min_key = min_key
        self.min_val = min_val


def _h(n: Optional[_Node]) -> int:
    return 0 if n is None else n.height


def _sz(n: Optional[_Node]) -> int:
    return 0 if n is None else n.size


def _make(
    ops: MonotonePriorityAction,
    key: object,
    prio: object,
    val: object,
    left: Optional[_Node],
    right: Optional[_Node],
) -> _Node:
    mp, mk, mv = prio, key, val
    if left is not None and left.min_prio < mp:  # type: ignore[operator]
        mp, mk, mv = left.min_prio, left.min_key, left.min_val
    if right is not None and right.min_prio < mp:  # type: ignore[operator]
        mp, mk, mv = right.min_prio, right.min_key, right.min_val
    hl = _h(left)
    hr = _h(right)
    return _Node(
        key, prio, val,
        left, right,
        (hl if hl > hr else hr) + 1,
        1 + _sz(left) + _sz(right),
        ops.identity(),
        mp, mk, mv,
    )


def _act(ops: MonotonePriorityAction, action: object, node: Optional[_Node]) -> Optional[_Node]:
    """O(1) worst-case monotone priority action on a whole subtree."""
    if node is None or ops.is_identity(action):
        return node
    return _Node(
        node.key, node.prio, node.val,
        node.left, node.right, node.height, node.size,
        ops.compose(action, node.tag),
        ops.apply(action, node.min_prio),
        node.min_key,
        node.min_val,
    )


def _push(ops: MonotonePriorityAction, node: _Node) -> Tuple[object, object, object, Optional[_Node], Optional[_Node]]:
    t = node.tag
    if ops.is_identity(t):
        return node.key, node.prio, node.val, node.left, node.right
    return (
        node.key,
        ops.apply(t, node.prio),
        node.val,
        _act(ops, t, node.left),
        _act(ops, t, node.right),
    )


def _balance(
    ops: MonotonePriorityAction,
    key: object, prio: object, val: object,
    left: Optional[_Node], right: Optional[_Node],
) -> _Node:
    hl = _h(left)
    hr = _h(right)
    if hl > hr + 1:
        assert left is not None
        lk, lp, lv, ll, lr = _push(ops, left)
        if _h(ll) >= _h(lr):
            return _make(ops, lk, lp, lv, ll, _make(ops, key, prio, val, lr, right))
        assert lr is not None
        lrk, lrp, lrv, lrl, lrr = _push(ops, lr)
        return _make(
            ops, lrk, lrp, lrv,
            _make(ops, lk, lp, lv, ll, lrl),
            _make(ops, key, prio, val, lrr, right),
        )
    if hr > hl + 1:
        assert right is not None
        rk, rp, rv, rl, rr = _push(ops, right)
        if _h(rr) >= _h(rl):
            return _make(ops, rk, rp, rv, _make(ops, key, prio, val, left, rl), rr)
        assert rl is not None
        rlk, rlp, rlv, rll, rlr = _push(ops, rl)
        return _make(
            ops, rlk, rlp, rlv,
            _make(ops, key, prio, val, left, rll),
            _make(ops, rk, rp, rv, rlr, rr),
        )
    return _make(ops, key, prio, val, left, right)


def _join_pivot(
    ops: MonotonePriorityAction,
    left: Optional[_Node],
    key: object, prio: object, val: object,
    right: Optional[_Node],
) -> _Node:
    hl = _h(left)
    hr = _h(right)
    if hl > hr + 1:
        assert left is not None
        lk, lp, lv, ll, lr = _push(ops, left)
        return _balance(ops, lk, lp, lv, ll, _join_pivot(ops, lr, key, prio, val, right))
    if hr > hl + 1:
        assert right is not None
        rk, rp, rv, rl, rr = _push(ops, right)
        return _balance(ops, rk, rp, rv, _join_pivot(ops, left, key, prio, val, rl), rr)
    return _make(ops, key, prio, val, left, right)


def _pop_min_key(ops: MonotonePriorityAction, node: _Node) -> Tuple[Tuple[object, object, object], Optional[_Node]]:
    k, p, v, l, r = _push(ops, node)
    if l is None:
        return (k, p, v), r
    item, nl = _pop_min_key(ops, l)
    return item, _balance(ops, k, p, v, nl, r)


def _pop_max_key(ops: MonotonePriorityAction, node: _Node) -> Tuple[Optional[_Node], Tuple[object, object, object]]:
    k, p, v, l, r = _push(ops, node)
    if r is None:
        return l, (k, p, v)
    nr, item = _pop_max_key(ops, r)
    return _balance(ops, k, p, v, l, nr), item


def _join_disjoint(ops: MonotonePriorityAction, left: Optional[_Node], right: Optional[_Node]) -> Optional[_Node]:
    if left is None:
        return right
    if right is None:
        return left
    if left.height >= right.height:
        nl, (k, p, v) = _pop_max_key(ops, left)
        return _join_pivot(ops, nl, k, p, v, right)
    (k, p, v), nr = _pop_min_key(ops, right)
    return _join_pivot(ops, left, k, p, v, nr)


def _split_key(
    ops: MonotonePriorityAction,
    node: Optional[_Node],
    target_key: object,
) -> Tuple[Optional[_Node], Optional[Tuple[object, object, object]], Optional[_Node]]:
    """Split into (keys < target_key, optional exact match (k, p, v), keys > target_key)."""
    if node is None:
        return None, None, None
    k, p, v, l, r = _push(ops, node)
    if target_key == k:
        return l, (k, p, v), r
    if target_key < k:  # type: ignore[operator]
        ll, found, lr = _split_key(ops, l, target_key)
        return ll, found, _join_pivot(ops, lr, k, p, v, r)
    rl, found, rr = _split_key(ops, r, target_key)
    return _join_pivot(ops, l, k, p, v, rl), found, rr


def _upsert(ops: MonotonePriorityAction, node: Optional[_Node], key: object, prio: object, val: object) -> _Node:
    if node is None:
        return _make(ops, key, prio, val, None, None)
    k, p, v, l, r = _push(ops, node)
    if key == k:
        return _make(ops, key, prio, val, l, r)
    if key < k:  # type: ignore[operator]
        return _balance(ops, k, p, v, _upsert(ops, l, key, prio, val), r)
    return _balance(ops, k, p, v, l, _upsert(ops, r, key, prio, val))


def _delete_key(ops: MonotonePriorityAction, node: Optional[_Node], key: object) -> Tuple[Optional[_Node], bool]:
    if node is None:
        return None, False
    k, p, v, l, r = _push(ops, node)
    if key < k:  # type: ignore[operator]
        nl, removed = _delete_key(ops, l, key)
        return (_balance(ops, k, p, v, nl, r), True) if removed else (node, False)
    if key > k:  # type: ignore[operator]
        nr, removed = _delete_key(ops, r, key)
        return (_balance(ops, k, p, v, l, nr), True) if removed else (node, False)
    return _join_disjoint(ops, l, r), True


# ---------------------------------------------------------------------------
# Zero-Allocation Queries & O(r log(n/r + 1)) Batch Threshold Eviction
# ---------------------------------------------------------------------------

def _lookup(ops: MonotonePriorityAction, node: Optional[_Node], key: object, acc_tag: object) -> Optional[Tuple[object, object]]:
    while node is not None:
        eff = ops.compose(acc_tag, node.tag)
        if key == node.key:
            return ops.apply(eff, node.prio), node.val
        if key < node.key:  # type: ignore[operator]
            node = node.left
        else:
            node = node.right
        acc_tag = eff
    return None


def _range_min(
    ops: MonotonePriorityAction,
    node: Optional[_Node],
    k1: object,
    k2: object,
    lo_bound: Optional[object],
    hi_bound: Optional[object],
    acc_tag: object,
) -> Optional[Tuple[object, object, object]]:
    """Zero-allocation O(log n) minimum-priority entry over inclusive key range [k1, k2]."""
    if node is None:
        return None
    eff = ops.compose(acc_tag, node.tag)
    if lo_bound is not None and hi_bound is not None and lo_bound >= k1 and hi_bound <= k2:  # type: ignore[operator]
        return (node.min_key, ops.apply(eff, node.min_prio), node.min_val)

    best: Optional[Tuple[object, object, object]] = None
    if node.left is not None and k1 < node.key:  # type: ignore[operator]
        cand = _range_min(ops, node.left, k1, k2, lo_bound, node.key, eff)
        if cand is not None:
            best = cand
    if k1 <= node.key <= k2:  # type: ignore[operator]
        cur_p = ops.apply(eff, node.prio)
        if best is None or cur_p < best[1]:  # type: ignore[operator]
            best = (node.key, cur_p, node.val)
    if node.right is not None and k2 > node.key:  # type: ignore[operator]
        cand = _range_min(ops, node.right, k1, k2, node.key, hi_bound, eff)
        if cand is not None and (best is None or cand[1] < best[1]):  # type: ignore[operator]
            best = cand
    return best


def _at_most(
    ops: MonotonePriorityAction,
    node: Optional[_Node],
    p_max: object,
    acc_tag: object,
    out: List[Tuple[object, object, object]],
) -> None:
    if node is None:
        return
    eff_min = ops.apply(acc_tag, node.min_prio)
    if eff_min > p_max:  # type: ignore[operator]
        return
    eff = ops.compose(acc_tag, node.tag)
    _at_most(ops, node.left, p_max, eff, out)
    cur_p = ops.apply(eff, node.prio)
    if cur_p <= p_max:  # type: ignore[operator]
        out.append((node.key, cur_p, node.val))
    _at_most(ops, node.right, p_max, eff, out)


def _extract_at_most(
    ops: MonotonePriorityAction,
    node: Optional[_Node],
    p_max: object,
    evicted: List[Tuple[object, object, object]],
) -> Optional[_Node]:
    """Pruned join-based batch threshold eviction in O(r log(n / r + 1) + 1) worst-case!"""
    if node is None or node.min_prio > p_max:  # type: ignore[operator]
        return node
    k, p, v, l, r = _push(ops, node)
    rem_l = _extract_at_most(ops, l, p_max, evicted)
    if p <= p_max:  # type: ignore[operator]
        evicted.append((k, p, v))
        rem_r = _extract_at_most(ops, r, p_max, evicted)
        return _join_disjoint(ops, rem_l, rem_r)
    rem_r = _extract_at_most(ops, r, p_max, evicted)
    return _join_pivot(ops, rem_l, k, p, v, rem_r)


# ---------------------------------------------------------------------------
# Public Immutable Persistent API
# ---------------------------------------------------------------------------

class MonotonePrioritySearchQueue(Generic[K, P, V, A]):
    """Fully persistent keyed priority search queue with O(1) global monotone
    priority actions, O(log n) key-range priority actions, and O(r log(n/r + 1))
    atomic batch threshold eviction.
    """

    __slots__ = ("_ops", "_root")

    def __init__(self, ops: MonotonePriorityAction[P, A], root: Optional[_Node] = None) -> None:
        self._ops = ops
        self._root = root

    @classmethod
    def empty(cls, ops: MonotonePriorityAction[P, A]) -> MonotonePrioritySearchQueue[K, P, V, A]:
        return cls(ops, None)

    @classmethod
    def from_entries(
        cls,
        ops: MonotonePriorityAction[P, A],
        entries: Iterable[Tuple[K, P, V]],
    ) -> MonotonePrioritySearchQueue[K, P, V, A]:
        root: Optional[_Node] = None
        for k, p, v in entries:
            root = _upsert(ops, root, k, p, v)
        return cls(ops, root)

    def __len__(self) -> int:
        return _sz(self._root)

    def is_empty(self) -> bool:
        return self._root is None

    def find_min(self) -> Tuple[K, P, V]:
        """O(1) worst-case minimum-priority entry (key, priority, value)."""
        if self._root is None:
            raise IndexError("find_min on empty queue")
        return (self._root.min_key, self._root.min_prio, self._root.min_val)  # type: ignore[return-value]

    def transform_all(self, action: A) -> MonotonePrioritySearchQueue[K, P, V, A]:
        """O(1) worst-case global monotone priority transformation."""
        return MonotonePrioritySearchQueue(self._ops, _act(self._ops, action, self._root))

    def lookup(self, key: K) -> Optional[Tuple[P, V]]:
        """O(log n) worst-case, O(1) heap-allocation lookup of (priority, value)."""
        return _lookup(self._ops, self._root, key, self._ops.identity())  # type: ignore[return-value]

    def upsert(self, key: K, prio: P, val: V) -> MonotonePrioritySearchQueue[K, P, V, A]:
        """O(log n) worst-case persistent insert or priority/value update."""
        return MonotonePrioritySearchQueue(self._ops, _upsert(self._ops, self._root, key, prio, val))

    def delete(self, key: K) -> MonotonePrioritySearchQueue[K, P, V, A]:
        """O(log n) worst-case persistent deletion by key."""
        nr, _ = _delete_key(self._ops, self._root, key)
        return MonotonePrioritySearchQueue(self._ops, nr)

    def delete_min(self) -> Tuple[Tuple[K, P, V], MonotonePrioritySearchQueue[K, P, V, A]]:
        """O(log n) worst-case pop of minimum-priority entry."""
        entry = self.find_min()
        nr, _ = _delete_key(self._ops, self._root, entry[0])
        return entry, MonotonePrioritySearchQueue(self._ops, nr)

    def range_min(self, k1: K, k2: K) -> Optional[Tuple[K, P, V]]:
        """O(log n) worst-case, O(1) heap-allocation min-priority entry in inclusive [k1, k2]."""
        if k1 > k2:  # type: ignore[operator]
            return None
        return _range_min(self._ops, self._root, k1, k2, None, None, self._ops.identity())  # type: ignore[return-value]

    def transform_key_range(self, k1: K, k2: K, action: A) -> MonotonePrioritySearchQueue[K, P, V, A]:
        """O(log n) worst-case monotone priority transformation on all keys in inclusive [k1, k2]."""
        if self._root is None or k1 > k2 or self._ops.is_identity(action):  # type: ignore[operator]
            return self
        left, m1, rest = _split_key(self._ops, self._root, k1)
        mid, m2, right = _split_key(self._ops, rest, k2)
        if m1 is not None:
            mid = _join_pivot(self._ops, None, m1[0], m1[1], m1[2], mid)
        if m2 is not None:
            mid = _join_pivot(self._ops, mid, m2[0], m2[1], m2[2], None)
        mid = _act(self._ops, action, mid)
        merged = _join_disjoint(self._ops, left, _join_disjoint(self._ops, mid, right))
        return MonotonePrioritySearchQueue(self._ops, merged)

    def at_most(self, p_max: P) -> List[Tuple[K, P, V]]:
        """O(r log(n / r + 1) + 1) worst-case enumeration of all entries with prio <= p_max (in key order)."""
        out: List[Tuple[object, object, object]] = []
        _at_most(self._ops, self._root, p_max, self._ops.identity(), out)
        return out  # type: ignore[return-value]

    def extract_at_most(self, p_max: P) -> Tuple[List[Tuple[K, P, V]], MonotonePrioritySearchQueue[K, P, V, A]]:
        """O(r log(n / r + 1) + 1) worst-case atomic batch eviction of all entries with prio <= p_max."""
        evicted: List[Tuple[object, object, object]] = []
        rem = _extract_at_most(self._ops, self._root, p_max, evicted)
        return evicted, MonotonePrioritySearchQueue(self._ops, rem)  # type: ignore[return-value]

    def extract_range_at_most(
        self,
        k1: K,
        k2: K,
        p_max: P,
    ) -> Tuple[List[Tuple[K, P, V]], MonotonePrioritySearchQueue[K, P, V, A]]:
        """O(log n + r log(n / r + 1)) worst-case atomic batch eviction in inclusive [k1, k2] with prio <= p_max."""
        if self._root is None or k1 > k2:  # type: ignore[operator]
            return [], self
        left, m1, rest = _split_key(self._ops, self._root, k1)
        mid, m2, right = _split_key(self._ops, rest, k2)
        if m1 is not None:
            mid = _join_pivot(self._ops, None, m1[0], m1[1], m1[2], mid)
        if m2 is not None:
            mid = _join_pivot(self._ops, mid, m2[0], m2[1], m2[2], None)
        evicted: List[Tuple[object, object, object]] = []
        rem_mid = _extract_at_most(self._ops, mid, p_max, evicted)
        merged = _join_disjoint(self._ops, left, _join_disjoint(self._ops, rem_mid, right))
        return evicted, MonotonePrioritySearchQueue(self._ops, merged)  # type: ignore[return-value]
