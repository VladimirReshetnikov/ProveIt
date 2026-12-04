"""Baseline persistent data structures for empirical comparison against APFT.

1. PersistentImplicitAVL: Path-copied implicit AVL tree with lazy monoid actions
   and reversal (matching Durable7's RangeUpdateSequence design).
   - apply_all / reverse: O(1)
   - push_front / push_back / pop_front / pop_back: O(log n)
   - concat(A, B): O(|log |A| - log |B|| + 1)
   - split_at / get / set / apply_range / reverse_range / query_range: O(log n)

2. NaivePersistentFingerTree: Standard Hinze-Paterson persistent measured finger
   tree (APFT without lazy range actions; apply_all and apply_range rebuild the
   affected range in Theta(r - l)).
"""

from __future__ import annotations

from typing import Generic, Iterable, Iterator, Optional, Tuple, TypeVar

from apft import ActedMonoid, ActedPersistentFingerTree, _AlgebraOps

T = TypeVar("T")
M = TypeVar("M")
A = TypeVar("A")


# ---------------------------------------------------------------------------
# Baseline 1: Persistent Implicit AVL with Lazy Actions (RangeUpdateSequence)
# ---------------------------------------------------------------------------

class _AVLNode:
    __slots__ = ("val", "left", "right", "height", "tag", "dual")

    def __init__(
        self,
        val: object,
        left: Optional[_AVLNode],
        right: Optional[_AVLNode],
        height: int,
        tag: tuple,
        dual: tuple,
    ) -> None:
        self.val = val
        self.left = left
        self.right = right
        self.height = height
        self.tag = tag
        self.dual = dual


def _h(n: Optional[_AVLNode]) -> int:
    return 0 if n is None else n.height


def _sz(n: Optional[_AVLNode]) -> int:
    return 0 if n is None else n.dual[0]


def _avl_act(ops: _AlgebraOps, tag: tuple, node: Optional[_AVLNode]) -> Optional[_AVLNode]:
    if node is None or ops.is_id_tag(tag):
        return node
    return _AVLNode(
        node.val,
        node.left,
        node.right,
        node.height,
        ops.compose_tag(tag, node.tag),
        ops.act_dual(tag, node.dual),
    )


def _avl_make(ops: _AlgebraOps, val: object, left: Optional[_AVLNode], right: Optional[_AVLNode]) -> _AVLNode:
    hl = _h(left)
    hr = _h(right)
    d = ops.leaf_dual(val)
    if left is not None:
        d = ops.combine_dual(left.dual, d)
    if right is not None:
        d = ops.combine_dual(d, right.dual)
    return _AVLNode(val, left, right, (hl if hl > hr else hr) + 1, ops.id_tag, d)


def _avl_push(ops: _AlgebraOps, node: _AVLNode) -> Tuple[object, Optional[_AVLNode], Optional[_AVLNode]]:
    t = node.tag
    if ops.is_id_tag(t):
        return node.val, node.left, node.right
    val = ops.alg.act_elem(t[1], node.val) if not ops.alg.is_id_action(t[1]) else node.val
    l = _avl_act(ops, t, node.left)
    r = _avl_act(ops, t, node.right)
    if t[0]:
        return val, r, l
    return val, l, r


def _avl_balance(ops: _AlgebraOps, val: object, left: Optional[_AVLNode], right: Optional[_AVLNode]) -> _AVLNode:
    hl = _h(left)
    hr = _h(right)
    if hl > hr + 1:
        assert left is not None
        lv, ll, lr = _avl_push(ops, left)
        if _h(ll) >= _h(lr):
            return _avl_make(ops, lv, ll, _avl_make(ops, val, lr, right))
        assert lr is not None
        lrv, lrl, lrr = _avl_push(ops, lr)
        return _avl_make(ops, lrv, _avl_make(ops, lv, ll, lrl), _avl_make(ops, val, lrr, right))
    if hr > hl + 1:
        assert right is not None
        rv, rl, rr = _avl_push(ops, right)
        if _h(rr) >= _h(rl):
            return _avl_make(ops, rv, _avl_make(ops, val, left, rl), rr)
        assert rl is not None
        rlv, rll, rlr = _avl_push(ops, rl)
        return _avl_make(ops, rlv, _avl_make(ops, val, left, rll), _avl_make(ops, rv, rlr, rr))
    return _avl_make(ops, val, left, right)


def _avl_join_with_pivot(
    ops: _AlgebraOps,
    left: Optional[_AVLNode],
    val: object,
    right: Optional[_AVLNode],
) -> _AVLNode:
    hl = _h(left)
    hr = _h(right)
    if hl > hr + 1:
        assert left is not None
        lv, ll, lr = _avl_push(ops, left)
        return _avl_balance(ops, lv, ll, _avl_join_with_pivot(ops, lr, val, right))
    if hr > hl + 1:
        assert right is not None
        rv, rl, rr = _avl_push(ops, right)
        return _avl_balance(ops, rv, _avl_join_with_pivot(ops, left, val, rl), rr)
    return _avl_make(ops, val, left, right)


def _avl_pop_min(ops: _AlgebraOps, node: _AVLNode) -> Tuple[object, Optional[_AVLNode]]:
    v, l, r = _avl_push(ops, node)
    if l is None:
        return v, r
    mv, nl = _avl_pop_min(ops, l)
    return mv, _avl_balance(ops, v, nl, r)


def _avl_pop_max(ops: _AlgebraOps, node: _AVLNode) -> Tuple[Optional[_AVLNode], object]:
    v, l, r = _avl_push(ops, node)
    if r is None:
        return l, v
    nr, mv = _avl_pop_max(ops, r)
    return _avl_balance(ops, v, l, nr), mv


def _avl_concat(ops: _AlgebraOps, left: Optional[_AVLNode], right: Optional[_AVLNode]) -> Optional[_AVLNode]:
    if left is None:
        return right
    if right is None:
        return left
    if _h(left) >= _h(right):
        nl, pivot = _avl_pop_max(ops, left)
        return _avl_join_with_pivot(ops, nl, pivot, right)
    pivot, nr = _avl_pop_min(ops, right)
    return _avl_join_with_pivot(ops, left, pivot, nr)


def _avl_split(ops: _AlgebraOps, node: Optional[_AVLNode], idx: int) -> Tuple[Optional[_AVLNode], Optional[_AVLNode]]:
    if node is None:
        return None, None
    if idx <= 0:
        return None, node
    if idx >= node.dual[0]:
        return node, None
    v, l, r = _avl_push(ops, node)
    lsz = _sz(l)
    if idx == lsz:
        return l, _avl_join_with_pivot(ops, None, v, r)
    if idx < lsz:
        ll, lr = _avl_split(ops, l, idx)
        return ll, _avl_join_with_pivot(ops, lr, v, r)
    rl, rr = _avl_split(ops, r, idx - lsz - 1)
    return _avl_join_with_pivot(ops, l, v, rl), rr


def _avl_get(ops: _AlgebraOps, node: Optional[_AVLNode], idx: int, acc_tag: tuple) -> object:
    while node is not None:
        eff = ops.compose_tag(acc_tag, node.tag)
        if eff[0]:
            idx = node.dual[0] - 1 - idx
            eff = (False, eff[1])
        lsz = _sz(node.left)
        if idx < lsz:
            node = node.left
            acc_tag = eff
        elif idx == lsz:
            return ops.alg.act_elem(eff[1], node.val) if not ops.alg.is_id_action(eff[1]) else node.val
        else:
            idx -= lsz + 1
            node = node.right
            acc_tag = eff
    raise IndexError("index out of bounds in AVL")


def _avl_query(ops: _AlgebraOps, node: Optional[_AVLNode], l: int, r: int, acc_tag: tuple) -> tuple:
    if node is None or l >= r:
        return ops.empty_dual
    n = node.dual[0]
    if l <= 0 and r >= n:
        return ops.act_dual(acc_tag, node.dual)
    eff = ops.compose_tag(acc_tag, node.tag)
    rev = eff[0]
    if rev:
        l, r = n - r, n - l
        eff_no_rev = (False, eff[1])
    else:
        eff_no_rev = eff
    lsz = _sz(node.left)
    res = ops.empty_dual
    if l < lsz:
        res = ops.combine_dual(res, _avl_query(ops, node.left, l, min(r, lsz), eff_no_rev))
    if l <= lsz < r:
        vd = ops.act_dual(eff_no_rev, ops.leaf_dual(node.val))
        res = ops.combine_dual(res, vd)
    if r > lsz + 1:
        res = ops.combine_dual(res, _avl_query(ops, node.right, max(0, l - lsz - 1), r - lsz - 1, eff_no_rev))
    if rev and not ops.is_comm:
        return (res[0], res[2], res[1])
    return res


class PersistentImplicitAVL(Generic[T, M, A]):
    """Path-copied implicit AVL sequence with lazy actions (Durable7 RangeUpdateSequence baseline)."""

    __slots__ = ("_ops", "_root")

    def __init__(self, ops: _AlgebraOps[T, M, A], root: Optional[_AVLNode]) -> None:
        self._ops = ops
        self._root = root

    @classmethod
    def empty(cls, algebra: ActedMonoid[T, M, A]) -> PersistentImplicitAVL[T, M, A]:
        return cls(_AlgebraOps(algebra), None)

    @classmethod
    def from_iterable(cls, algebra: ActedMonoid[T, M, A], items: Iterable[T]) -> PersistentImplicitAVL[T, M, A]:
        ops = _AlgebraOps(algebra)
        arr = list(items)

        def build(lo: int, hi: int) -> Optional[_AVLNode]:
            if lo >= hi:
                return None
            mid = (lo + hi) // 2
            return _avl_make(ops, arr[mid], build(lo, mid), build(mid + 1, hi))

        return cls(ops, build(0, len(arr)))

    def __len__(self) -> int:
        return _sz(self._root)

    def measure_all(self) -> M:
        return self._ops.empty_m if self._root is None else self._root.dual[1]

    def apply_all(self, action: A) -> PersistentImplicitAVL[T, M, A]:
        return PersistentImplicitAVL(self._ops, _avl_act(self._ops, (False, action), self._root))

    def reverse(self) -> PersistentImplicitAVL[T, M, A]:
        return PersistentImplicitAVL(self._ops, _avl_act(self._ops, self._ops.rev_tag, self._root))

    def push_front(self, x: T) -> PersistentImplicitAVL[T, M, A]:
        return PersistentImplicitAVL(self._ops, _avl_join_with_pivot(self._ops, None, x, self._root))

    def push_back(self, x: T) -> PersistentImplicitAVL[T, M, A]:
        return PersistentImplicitAVL(self._ops, _avl_join_with_pivot(self._ops, self._root, x, None))

    def pop_front(self) -> Tuple[T, PersistentImplicitAVL[T, M, A]]:
        assert self._root is not None
        x, rest = _avl_pop_min(self._ops, self._root)
        return x, PersistentImplicitAVL(self._ops, rest)  # type: ignore[return-value]

    def pop_back(self) -> Tuple[PersistentImplicitAVL[T, M, A], T]:
        assert self._root is not None
        init, x = _avl_pop_max(self._ops, self._root)
        return PersistentImplicitAVL(self._ops, init), x  # type: ignore[return-value]

    def concat(self, other: PersistentImplicitAVL[T, M, A]) -> PersistentImplicitAVL[T, M, A]:
        return PersistentImplicitAVL(self._ops, _avl_concat(self._ops, self._root, other._root))

    def get(self, index: int) -> T:
        return _avl_get(self._ops, self._root, index, self._ops.id_tag)  # type: ignore[return-value]

    def apply_range(self, start: int, stop: int, action: A) -> PersistentImplicitAVL[T, M, A]:
        left, rest = _avl_split(self._ops, self._root, start)
        mid, right = _avl_split(self._ops, rest, stop - start)
        mid2 = _avl_act(self._ops, (False, action), mid)
        return PersistentImplicitAVL(self._ops, _avl_concat(self._ops, left, _avl_concat(self._ops, mid2, right)))

    def query_range(self, start: int, stop: int) -> M:
        return _avl_query(self._ops, self._root, start, stop, self._ops.id_tag)[1]


# ---------------------------------------------------------------------------
# Baseline 2: Standard Finger Tree without Lazy Range-Update Tags
# ---------------------------------------------------------------------------

class StandardFingerTreeBaseline(Generic[T, M, A]):
    """Standard Hinze-Paterson finger tree baseline: O(1) amortized endpoints,
    O(log min(n, m)) concat, O(log min(i, n-i)) split/get, but Theta(r - l)
    for apply_range / apply_all because it lacks lazy monoid action tags.
    """

    def __init__(self, alg: ActedMonoid[T, M, A], inner: ActedPersistentFingerTree[T, M, A]) -> None:
        self._alg = alg
        self._inner = inner

    @classmethod
    def from_iterable(cls, alg: ActedMonoid[T, M, A], items: Iterable[T]) -> StandardFingerTreeBaseline[T, M, A]:
        return cls(alg, ActedPersistentFingerTree.from_iterable(alg, items))

    def __len__(self) -> int:
        return len(self._inner)

    def push_front(self, x: T) -> StandardFingerTreeBaseline[T, M, A]:
        return StandardFingerTreeBaseline(self._alg, self._inner.push_front(x))

    def push_back(self, x: T) -> StandardFingerTreeBaseline[T, M, A]:
        return StandardFingerTreeBaseline(self._alg, self._inner.push_back(x))

    def pop_front(self) -> Tuple[T, StandardFingerTreeBaseline[T, M, A]]:
        x, rest = self._inner.pop_front()
        return x, StandardFingerTreeBaseline(self._alg, rest)

    def pop_back(self) -> Tuple[StandardFingerTreeBaseline[T, M, A], T]:
        init, x = self._inner.pop_back()
        return StandardFingerTreeBaseline(self._alg, init), x

    def concat(self, other: StandardFingerTreeBaseline[T, M, A]) -> StandardFingerTreeBaseline[T, M, A]:
        return StandardFingerTreeBaseline(self._alg, self._inner.concat(other._inner))

    def get(self, i: int) -> T:
        return self._inner.get(i)

    def query_range(self, l: int, r: int) -> M:
        return self._inner.query_range(l, r)

    def apply_all(self, action: A) -> StandardFingerTreeBaseline[T, M, A]:
        rebuilt = [self._alg.act_elem(action, x) for x in self._inner]
        return StandardFingerTreeBaseline.from_iterable(self._alg, rebuilt)

    def apply_range(self, l: int, r: int, action: A) -> StandardFingerTreeBaseline[T, M, A]:
        left, rest = self._inner.split_at(l)
        mid, right = rest.split_at(r - l)
        rebuilt = ActedPersistentFingerTree.from_iterable(
            self._alg, (self._alg.act_elem(action, x) for x in mid)
        )
        return StandardFingerTreeBaseline(self._alg, left.concat(rebuilt).concat(right))
