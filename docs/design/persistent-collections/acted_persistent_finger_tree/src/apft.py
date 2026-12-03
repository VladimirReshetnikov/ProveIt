"""Acted Persistent Finger Tree (APFT).

A fully persistent, branching-safe measured 2-3 finger tree supporting:
  - O(1) worst-case peek_front, peek_back, measure_all, len, apply_all, reverse
  - O(1) amortized push_front, push_back, pop_front, pop_back (even under branching)
  - O(log min(|A|, |B|)) amortized concat
  - O(log min(i, n - i)) amortized get (O(1) heap alloc), set, split_at
  - O(log(min(l, n - l) + 1) + log(min(r - l, n - r) + 1)) <= O(log n) amortized
    apply_range and reverse_range for arbitrary (possibly non-invertible) monoid
    actions over arbitrary (possibly non-commutative) monoidal measures
  - O(log n) zero-allocation query_range (finger-localized near endpoints)

Key structural innovation: every middle suspension is stored as a
Measured Tagged Thunk `_TaggedThunk(tag, dual, cell)` whose exact effective
dualized measure `dual = (length, fwd, bwd)` is maintained strictly in O(1)
without ever forcing the underlying shared `_MemoCell`. This preserves Okasaki's
persistent banker's-method debit invariant even in strict languages and even for
non-invertible actions over non-commutative, non-cancellative monoids.

Zero external dependencies; requires Python 3.10+.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from typing import Callable, Generic, Iterable, Iterator, Optional, Sequence, Tuple, TypeVar

T = TypeVar("T")
M = TypeVar("M")
A = TypeVar("A")


# ---------------------------------------------------------------------------
# Algebraic Interface: Acted Monoid
# ---------------------------------------------------------------------------

class ActedMonoid(ABC, Generic[T, M, A]):
    """Algebraic specification for an Acted Persistent Finger Tree.

    Defines:
      - A (possibly non-commutative) monoid (M, combine, empty_measure)
      - An element measure map mu: T -> M
      - A (possibly non-invertible) monoid of actions (A, compose_action, id_action)
        acting on T and M such that:
          1. id_action acts as the identity on T and M.
          2. compose_action(outer, inner) acts as outer(inner(x)).
          3. act_measure(a, combine(m1, m2), n1 + n2)
             == combine(act_measure(a, m1, n1), act_measure(a, m2, n2)).
          4. act_measure(a, measure_elem(x), 1) == measure_elem(act_elem(a, x)).
    """

    is_commutative: bool = False

    @abstractmethod
    def empty_measure(self) -> M:
        """Identity element of M."""

    @abstractmethod
    def measure_elem(self, x: T) -> M:
        """Lift a single element x into M."""

    @abstractmethod
    def combine(self, left: M, right: M) -> M:
        """Associative monoid product left (+) right."""

    @abstractmethod
    def id_action(self) -> A:
        """Identity element of the action monoid A."""

    def is_id_action(self, a: A) -> bool:
        """Return True iff action a is the identity."""
        return a == self.id_action()

    @abstractmethod
    def compose_action(self, outer: A, inner: A) -> A:
        """Return action representing x -> outer(inner(x))."""

    @abstractmethod
    def act_elem(self, a: A, x: T) -> T:
        """Apply action a to a single leaf element x."""

    @abstractmethod
    def act_measure(self, a: A, m: M, length: int) -> M:
        """Apply action a to a measure m summarizing `length` elements."""


# ---------------------------------------------------------------------------
# Concrete Widely Useful Algebras
# ---------------------------------------------------------------------------

class AffineAssignSumMinMaxAlgebra(ActedMonoid[float, Tuple[float, float, float], Tuple[float, float]]):
    """Affine transformations x -> scale * x + shift (including non-invertible
    constant range assignment when scale == 0, and sign-flipping when scale < 0)
    with (sum, min, max) range aggregates.
    """

    is_commutative = True
    _INF = float("inf")
    _NINF = float("-inf")
    _ID = (1.0, 0.0)

    def empty_measure(self) -> Tuple[float, float, float]:
        return (0.0, self._INF, self._NINF)

    def measure_elem(self, x: float) -> Tuple[float, float, float]:
        return (x, x, x)

    def combine(
        self,
        left: Tuple[float, float, float],
        right: Tuple[float, float, float],
    ) -> Tuple[float, float, float]:
        return (
            left[0] + right[0],
            left[1] if left[1] < right[1] else right[1],
            left[2] if left[2] > right[2] else right[2],
        )

    def id_action(self) -> Tuple[float, float]:
        return self._ID

    def is_id_action(self, a: Tuple[float, float]) -> bool:
        return a[0] == 1.0 and a[1] == 0.0

    def compose_action(
        self,
        outer: Tuple[float, float],
        inner: Tuple[float, float],
    ) -> Tuple[float, float]:
        return (outer[0] * inner[0], outer[0] * inner[1] + outer[1])

    def act_elem(self, a: Tuple[float, float], x: float) -> float:
        return a[0] * x + a[1]

    def act_measure(
        self,
        a: Tuple[float, float],
        m: Tuple[float, float, float],
        length: int,
    ) -> Tuple[float, float, float]:
        if length == 0:
            return m
        scale, shift = a
        s = scale * m[0] + shift * length
        if scale >= 0.0:
            return (s, scale * m[1] + shift, scale * m[2] + shift)
        return (s, scale * m[2] + shift, scale * m[1] + shift)


class IntAffineAssignSumMinMaxAlgebra(ActedMonoid[int, Tuple[int, int, int], Tuple[int, int]]):
    """Exact integer affine transformations x -> scale * x + shift (scale == 0
    is non-invertible range assignment) with exact integer (sum, min, max).
    """

    is_commutative = True
    _BIG = 10**30
    _ID = (1, 0)

    def empty_measure(self) -> Tuple[int, int, int]:
        return (0, self._BIG, -self._BIG)

    def measure_elem(self, x: int) -> Tuple[int, int, int]:
        return (x, x, x)

    def combine(
        self,
        left: Tuple[int, int, int],
        right: Tuple[int, int, int],
    ) -> Tuple[int, int, int]:
        return (
            left[0] + right[0],
            left[1] if left[1] < right[1] else right[1],
            left[2] if left[2] > right[2] else right[2],
        )

    def id_action(self) -> Tuple[int, int]:
        return self._ID

    def is_id_action(self, a: Tuple[int, int]) -> bool:
        return a[0] == 1 and a[1] == 0

    def compose_action(self, outer: Tuple[int, int], inner: Tuple[int, int]) -> Tuple[int, int]:
        return (outer[0] * inner[0], outer[0] * inner[1] + outer[1])

    def act_elem(self, a: Tuple[int, int], x: int) -> int:
        return a[0] * x + a[1]

    def act_measure(self, a: Tuple[int, int], m: Tuple[int, int, int], length: int) -> Tuple[int, int, int]:
        if length == 0:
            return m
        scale, shift = a
        s = scale * m[0] + shift * length
        if scale >= 0:
            return (s, scale * m[1] + shift, scale * m[2] + shift)
        return (s, scale * m[2] + shift, scale * m[1] + shift)


class MonotoneClampMinMaxAlgebra(ActedMonoid[float, Tuple[float, float], Tuple[float, float]]):
    """Non-invertible monotone clamping x -> min(max(x, lo), hi) with (min, max) aggregates."""

    is_commutative = True
    _INF = float("inf")
    _NINF = float("-inf")
    _ID = (_NINF, _INF)

    def empty_measure(self) -> Tuple[float, float]:
        return (self._INF, self._NINF)

    def measure_elem(self, x: float) -> Tuple[float, float]:
        return (x, x)

    def combine(self, left: Tuple[float, float], right: Tuple[float, float]) -> Tuple[float, float]:
        return (
            left[0] if left[0] < right[0] else right[0],
            left[1] if left[1] > right[1] else right[1],
        )

    def id_action(self) -> Tuple[float, float]:
        return self._ID

    def is_id_action(self, a: Tuple[float, float]) -> bool:
        return a[0] == self._NINF and a[1] == self._INF

    @staticmethod
    def _clamp(x: float, lo: float, hi: float) -> float:
        if x < lo:
            return lo
        if x > hi:
            return hi
        return x

    def compose_action(
        self,
        outer: Tuple[float, float],
        inner: Tuple[float, float],
    ) -> Tuple[float, float]:
        lo1, hi1 = outer
        lo2, hi2 = inner
        return (self._clamp(lo2, lo1, hi1), self._clamp(hi2, lo1, hi1))

    def act_elem(self, a: Tuple[float, float], x: float) -> float:
        return self._clamp(x, a[0], a[1])

    def act_measure(self, a: Tuple[float, float], m: Tuple[float, float], length: int) -> Tuple[float, float]:
        if length == 0:
            return m
        lo, hi = a
        return (self._clamp(m[0], lo, hi), self._clamp(m[1], lo, hi))


class PolynomialHashAlgebra(ActedMonoid[int, Tuple[int, int], Tuple[int, int]]):
    """Non-commutative polynomial rolling hash monoid modulo prime P with
    affine/constant-assign actions (scale, shift) mod P.

    Measure is (hash_value, B^len mod P). Because APFT maintains dualized
    (forward, backward) measures automatically, palindrome checks on any
    subrange [l, r) run in O(log n) even after arbitrary range assignments,
    shifts, reversals, splits, and concatenations.
    """

    is_commutative = False

    def __init__(self, base: int = 911382323, mod: int = 1_000_000_007) -> None:
        self.base = base
        self.mod = mod
        self._inv_base_minus_1 = pow(base - 1, mod - 2, mod)
        self._id = (1, 0)

    def empty_measure(self) -> Tuple[int, int]:
        return (0, 1)

    def measure_elem(self, x: int) -> Tuple[int, int]:
        return (x % self.mod, self.base)

    def combine(self, left: Tuple[int, int], right: Tuple[int, int]) -> Tuple[int, int]:
        p = self.mod
        return ((left[0] * right[1] + right[0]) % p, (left[1] * right[1]) % p)

    def id_action(self) -> Tuple[int, int]:
        return self._id

    def is_id_action(self, a: Tuple[int, int]) -> bool:
        return a[0] == 1 and a[1] == 0

    def compose_action(self, outer: Tuple[int, int], inner: Tuple[int, int]) -> Tuple[int, int]:
        p = self.mod
        return ((outer[0] * inner[0]) % p, (outer[0] * inner[1] + outer[1]) % p)

    def act_elem(self, a: Tuple[int, int], x: int) -> int:
        return (a[0] * x + a[1]) % self.mod

    def act_measure(self, a: Tuple[int, int], m: Tuple[int, int], length: int) -> Tuple[int, int]:
        if length == 0:
            return m
        p = self.mod
        scale, shift = a
        h, bp = m
        geom = ((bp - 1) * self._inv_base_minus_1) % p
        return ((scale * h + shift * geom) % p, bp)


# ---------------------------------------------------------------------------
# Internal Representation: DualMeasure, Tag, Node, MemoCell, TaggedThunk, Tree
# ---------------------------------------------------------------------------

class _AlgebraOps(Generic[T, M, A]):
    """Internal helper wrapping an ActedMonoid with dual-measure & tag ops."""

    __slots__ = ("alg", "is_comm", "empty_m", "empty_dual", "id_act", "id_tag", "rev_tag", "empty_thunk")

    def __init__(self, alg: ActedMonoid[T, M, A]) -> None:
        self.alg = alg
        self.is_comm = alg.is_commutative
        self.empty_m = alg.empty_measure()
        self.empty_dual = (0, self.empty_m, self.empty_m)
        self.id_act = alg.id_action()
        self.id_tag = (False, self.id_act)
        self.rev_tag = (True, self.id_act)
        self.empty_thunk = _TaggedThunk(
            self.id_tag,
            self.empty_dual,
            _MemoCell(None, _EMPTY_SINGLETON),
        )

    def is_id_tag(self, tag: Tuple[bool, A]) -> bool:
        return (not tag[0]) and self.alg.is_id_action(tag[1])

    def compose_tag(self, outer: Tuple[bool, A], inner: Tuple[bool, A]) -> Tuple[bool, A]:
        if (not outer[0]) and self.alg.is_id_action(outer[1]):
            return inner
        if (not inner[0]) and self.alg.is_id_action(inner[1]):
            return outer
        return (outer[0] ^ inner[0], self.alg.compose_action(outer[1], inner[1]))

    def leaf_dual(self, x: T) -> Tuple[int, M, M]:
        m = self.alg.measure_elem(x)
        return (1, m, m)

    def combine_dual(
        self,
        d1: Tuple[int, M, M],
        d2: Tuple[int, M, M],
    ) -> Tuple[int, M, M]:
        if d1[0] == 0:
            return d2
        if d2[0] == 0:
            return d1
        n = d1[0] + d2[0]
        fwd = self.alg.combine(d1[1], d2[1])
        if self.is_comm:
            return (n, fwd, fwd)
        bwd = self.alg.combine(d2[2], d1[2])
        return (n, fwd, bwd)

    def act_dual(self, tag: Tuple[bool, A], d: Tuple[int, M, M]) -> Tuple[int, M, M]:
        n = d[0]
        if n == 0:
            return d
        rev, act = tag
        if self.alg.is_id_action(act):
            if not rev or self.is_comm:
                return d
            return (n, d[2], d[1])
        fwd = self.alg.act_measure(act, d[1], n)
        if self.is_comm:
            return (n, fwd, fwd)
        bwd = self.alg.act_measure(act, d[2], n)
        return (n, bwd, fwd) if rev else (n, fwd, bwd)


class _Node:
    """Internal 2- or 3-node carrying a pending tag and cached effective dual measure."""

    __slots__ = ("tag", "dual", "children")

    def __init__(self, tag: tuple, dual: tuple, children: tuple) -> None:
        self.tag = tag
        self.dual = dual
        self.children = children


class _MemoCell:
    """Shared memoized suspension cell for branching-safe persistence."""

    __slots__ = ("_fn", "_val", "_done")

    def __init__(self, fn: Optional[Callable[[], _Tree]], val: Optional[_Tree] = None) -> None:
        if fn is None:
            self._fn = None
            self._val = val
            self._done = True
        else:
            self._fn = fn
            self._val = None
            self._done = False

    def force(self) -> _Tree:
        if not self._done:
            self._val = self._fn()  # type: ignore[misc]
            self._fn = None
            self._done = True
        return self._val  # type: ignore[return-value]


class _TaggedThunk:
    """Measured Tagged Thunk: (pending tag, cached effective dual, shared memo cell).

    Applying a tag updates `tag` and `dual` in O(1) without forcing `cell`.
    """

    __slots__ = ("tag", "dual", "cell")

    def __init__(self, tag: tuple, dual: tuple, cell: _MemoCell) -> None:
        self.tag = tag
        self.dual = dual
        self.cell = cell


class _Tree:
    __slots__ = ()


class _Empty(_Tree):
    __slots__ = ()


_EMPTY_SINGLETON = _Empty()


class _Single(_Tree):
    __slots__ = ("elem", "dual")

    def __init__(self, elem: object, dual: tuple) -> None:
        self.elem = elem
        self.dual = dual


class _Deep(_Tree):
    __slots__ = ("tag", "dual", "pr", "mid", "sf")

    def __init__(
        self,
        tag: tuple,
        dual: tuple,
        pr: tuple,
        mid: _TaggedThunk,
        sf: tuple,
    ) -> None:
        self.tag = tag
        self.dual = dual
        self.pr = pr
        self.mid = mid
        self.sf = sf


# ---------------------------------------------------------------------------
# Core Tree Engine Functions (Polymorphic Over Nesting Level)
# ---------------------------------------------------------------------------

def _elem_dual(ops: _AlgebraOps, elem: object, is_leaf: bool) -> tuple:
    if is_leaf:
        return ops.leaf_dual(elem)
    return elem.dual  # type: ignore[attr-defined]


def _act_elem(ops: _AlgebraOps, tag: tuple, elem: object, is_leaf: bool) -> object:
    if ops.is_id_tag(tag):
        return elem
    if is_leaf:
        if ops.alg.is_id_action(tag[1]):
            return elem
        return ops.alg.act_elem(tag[1], elem)
    node: _Node = elem  # type: ignore[assignment]
    return _Node(
        ops.compose_tag(tag, node.tag),
        ops.act_dual(tag, node.dual),
        node.children,
    )


def _act_digit(ops: _AlgebraOps, tag: tuple, digit: tuple, is_leaf: bool) -> tuple:
    if ops.is_id_tag(tag):
        return digit
    rev, act = tag
    if ops.alg.is_id_action(act):
        if is_leaf:
            return digit[::-1] if rev else digit
        items = tuple(_act_elem(ops, tag, e, False) for e in digit)
        return items[::-1] if rev else items
    items = tuple(_act_elem(ops, tag, e, is_leaf) for e in digit)
    return items[::-1] if rev else items


def _digit_dual(ops: _AlgebraOps, digit: tuple, is_leaf: bool) -> tuple:
    acc = ops.empty_dual
    for e in digit:
        acc = ops.combine_dual(acc, _elem_dual(ops, e, is_leaf))
    return acc


def _make_node(ops: _AlgebraOps, children: tuple, is_leaf: bool) -> _Node:
    return _Node(ops.id_tag, _digit_dual(ops, children, is_leaf), children)


def _unpack_node(ops: _AlgebraOps, node: _Node, child_is_leaf: bool) -> tuple:
    """Push node.tag one level down onto its 2 or 3 children in O(1)."""
    return _act_digit(ops, node.tag, node.children, child_is_leaf)


def _act_thunk(ops: _AlgebraOps, tag: tuple, tt: _TaggedThunk) -> _TaggedThunk:
    if ops.is_id_tag(tag) or tt.dual[0] == 0:
        return tt
    return _TaggedThunk(
        ops.compose_tag(tag, tt.tag),
        ops.act_dual(tag, tt.dual),
        tt.cell,
    )


def _tree_dual(ops: _AlgebraOps, tree: _Tree) -> tuple:
    if isinstance(tree, _Empty):
        return ops.empty_dual
    return tree.dual  # type: ignore[attr-defined]


def _act_tree(ops: _AlgebraOps, tag: tuple, tree: _Tree, is_leaf: bool) -> _Tree:
    if isinstance(tree, _Empty) or ops.is_id_tag(tag):
        return tree
    if isinstance(tree, _Single):
        e = _act_elem(ops, tag, tree.elem, is_leaf)
        return _Single(e, ops.act_dual(tag, tree.dual))
    assert isinstance(tree, _Deep)
    return _Deep(
        ops.compose_tag(tag, tree.tag),
        ops.act_dual(tag, tree.dual),
        tree.pr,
        tree.mid,
        tree.sf,
    )


def _force_thunk(ops: _AlgebraOps, tt: _TaggedThunk) -> _Tree:
    """Force the shared memoized suspension and apply its pending tag in O(1)."""
    raw = tt.cell.force()
    return _act_tree(ops, tt.tag, raw, False)


def _push_deep(ops: _AlgebraOps, node: _Deep, is_leaf: bool) -> Tuple[tuple, _TaggedThunk, tuple]:
    """Push a Deep node's tag onto pr, sf, and mid in O(1) WITHOUT forcing mid."""
    t = node.tag
    if ops.is_id_tag(t):
        return node.pr, node.mid, node.sf
    pr = _act_digit(ops, t, node.pr, is_leaf)
    sf = _act_digit(ops, t, node.sf, is_leaf)
    mid = _act_thunk(ops, t, node.mid)
    if t[0]:
        return sf, mid, pr
    return pr, mid, sf


def _make_deep(ops: _AlgebraOps, pr: tuple, mid: _TaggedThunk, sf: tuple, is_leaf: bool) -> _Deep:
    """Construct a Deep node in O(1) WITHOUT forcing mid (uses mid.dual)."""
    d = ops.combine_dual(
        ops.combine_dual(_digit_dual(ops, pr, is_leaf), mid.dual),
        _digit_dual(ops, sf, is_leaf),
    )
    return _Deep(ops.id_tag, d, pr, mid, sf)


def _value_thunk(ops: _AlgebraOps, tree: _Tree) -> _TaggedThunk:
    return _TaggedThunk(ops.id_tag, _tree_dual(ops, tree), _MemoCell(None, tree))


def _to_tree(ops: _AlgebraOps, items: Sequence[object], is_leaf: bool) -> _Tree:
    n = len(items)
    if n == 0:
        return _EMPTY_SINGLETON
    if n == 1:
        x = items[0]
        return _Single(x, _elem_dual(ops, x, is_leaf))
    if n <= 8:
        half = n // 2
        return _make_deep(ops, tuple(items[:half]), ops.empty_thunk, tuple(items[half:]), is_leaf)
    t: _Tree = _EMPTY_SINGLETON
    for x in items:
        t = _push_back(ops, t, x, is_leaf)
    return t


# ---------------------------------------------------------------------------
# Endpoint Operations: O(1) worst-case peek, O(1) amortized push/pop
# ---------------------------------------------------------------------------

def _peek_front(ops: _AlgebraOps, tree: _Tree, is_leaf: bool) -> object:
    if isinstance(tree, _Single):
        return tree.elem
    if isinstance(tree, _Deep):
        t = tree.tag
        raw = tree.sf[-1] if t[0] else tree.pr[0]
        return _act_elem(ops, t, raw, is_leaf)
    raise IndexError("peek_front on empty tree")


def _peek_back(ops: _AlgebraOps, tree: _Tree, is_leaf: bool) -> object:
    if isinstance(tree, _Single):
        return tree.elem
    if isinstance(tree, _Deep):
        t = tree.tag
        raw = tree.pr[0] if t[0] else tree.sf[-1]
        return _act_elem(ops, t, raw, is_leaf)
    raise IndexError("peek_back on empty tree")


def _push_front(ops: _AlgebraOps, elem: object, tree: _Tree, is_leaf: bool) -> _Tree:
    ed = _elem_dual(ops, elem, is_leaf)
    if isinstance(tree, _Empty):
        return _Single(elem, ed)
    if isinstance(tree, _Single):
        d = ops.combine_dual(ed, tree.dual)
        return _Deep(ops.id_tag, d, (elem,), ops.empty_thunk, (tree.elem,))
    assert isinstance(tree, _Deep)
    new_dual = ops.combine_dual(ed, tree.dual)
    pr, mid, sf = _push_deep(ops, tree, is_leaf)
    if len(pr) < 4:
        if len(pr) == 3:
            mid.cell.force()
        return _Deep(ops.id_tag, new_dual, (elem,) + pr, mid, sf)
    a, b, c, d_el = pr
    node3 = _make_node(ops, (b, c, d_el), is_leaf)
    new_mid_dual = ops.combine_dual(node3.dual, mid.dual)
    new_mid = _TaggedThunk(
        ops.id_tag,
        new_mid_dual,
        _MemoCell(lambda _m=mid, _n=node3: _push_front(ops, _n, _force_thunk(ops, _m), False)),
    )
    return _Deep(ops.id_tag, new_dual, (elem, a), new_mid, sf)


def _push_back(ops: _AlgebraOps, tree: _Tree, elem: object, is_leaf: bool) -> _Tree:
    ed = _elem_dual(ops, elem, is_leaf)
    if isinstance(tree, _Empty):
        return _Single(elem, ed)
    if isinstance(tree, _Single):
        d = ops.combine_dual(tree.dual, ed)
        return _Deep(ops.id_tag, d, (tree.elem,), ops.empty_thunk, (elem,))
    assert isinstance(tree, _Deep)
    new_dual = ops.combine_dual(tree.dual, ed)
    pr, mid, sf = _push_deep(ops, tree, is_leaf)
    if len(sf) < 4:
        if len(sf) == 3:
            mid.cell.force()
        return _Deep(ops.id_tag, new_dual, pr, mid, sf + (elem,))
    a, b, c, d_el = sf
    node3 = _make_node(ops, (a, b, c), is_leaf)
    new_mid_dual = ops.combine_dual(mid.dual, node3.dual)
    new_mid = _TaggedThunk(
        ops.id_tag,
        new_mid_dual,
        _MemoCell(lambda _m=mid, _n=node3: _push_back(ops, _force_thunk(ops, _m), _n, False)),
    )
    return _Deep(ops.id_tag, new_dual, pr, new_mid, (d_el, elem))


def _deep_l(ops: _AlgebraOps, pr: tuple, mid: _TaggedThunk, sf: tuple, is_leaf: bool) -> _Tree:
    if pr:
        return _make_deep(ops, pr, mid, sf, is_leaf)
    if mid.dual[0] == 0:
        return _to_tree(ops, sf, is_leaf)
    m_tree = _force_thunk(ops, mid)
    head_node, rest_mid = _pop_front_lazy(ops, m_tree, False)
    new_pr = _unpack_node(ops, head_node, is_leaf)  # type: ignore[arg-type]
    return _make_deep(ops, new_pr, rest_mid, sf, is_leaf)


def _deep_r(ops: _AlgebraOps, pr: tuple, mid: _TaggedThunk, sf: tuple, is_leaf: bool) -> _Tree:
    if sf:
        return _make_deep(ops, pr, mid, sf, is_leaf)
    if mid.dual[0] == 0:
        return _to_tree(ops, pr, is_leaf)
    m_tree = _force_thunk(ops, mid)
    init_mid, last_node = _pop_back_lazy(ops, m_tree, False)
    new_sf = _unpack_node(ops, last_node, is_leaf)  # type: ignore[arg-type]
    return _make_deep(ops, pr, init_mid, new_sf, is_leaf)


def _pop_front_lazy(ops: _AlgebraOps, tree: _Tree, is_leaf: bool) -> Tuple[object, _TaggedThunk]:
    """Pop front element in O(1) amortized, returning (elem, measured lazy tail thunk)."""
    if isinstance(tree, _Single):
        return tree.elem, ops.empty_thunk
    assert isinstance(tree, _Deep)
    pr, mid, sf = _push_deep(ops, tree, is_leaf)
    head = pr[0]
    if len(pr) > 1:
        if len(pr) == 2:
            mid.cell.force()
        tail_tree = _make_deep(ops, pr[1:], mid, sf, is_leaf)
        return head, _value_thunk(ops, tail_tree)
    # len(pr) == 1: tail's elements are exactly mid ++ sf, so its exact dual is
    # combine(mid.dual, digit_dual(sf)) — known in O(1) without forcing mid!
    tail_dual = ops.combine_dual(mid.dual, _digit_dual(ops, sf, is_leaf))
    tail_thunk = _TaggedThunk(
        ops.id_tag,
        tail_dual,
        _MemoCell(lambda _m=mid, _s=sf: _deep_l(ops, (), _m, _s, is_leaf)),
    )
    return head, tail_thunk


def _pop_back_lazy(ops: _AlgebraOps, tree: _Tree, is_leaf: bool) -> Tuple[_TaggedThunk, object]:
    """Pop back element in O(1) amortized, returning (measured lazy init thunk, elem)."""
    if isinstance(tree, _Single):
        return ops.empty_thunk, tree.elem
    assert isinstance(tree, _Deep)
    pr, mid, sf = _push_deep(ops, tree, is_leaf)
    last = sf[-1]
    if len(sf) > 1:
        if len(sf) == 2:
            mid.cell.force()
        init_tree = _make_deep(ops, pr, mid, sf[:-1], is_leaf)
        return _value_thunk(ops, init_tree), last
    init_dual = ops.combine_dual(_digit_dual(ops, pr, is_leaf), mid.dual)
    init_thunk = _TaggedThunk(
        ops.id_tag,
        init_dual,
        _MemoCell(lambda _p=pr, _m=mid: _deep_r(ops, _p, _m, (), is_leaf)),
    )
    return init_thunk, last


def _pop_front(ops: _AlgebraOps, tree: _Tree, is_leaf: bool) -> Tuple[object, _Tree]:
    if isinstance(tree, _Empty):
        raise IndexError("pop_front on empty tree")
    if isinstance(tree, _Single):
        return tree.elem, _EMPTY_SINGLETON
    assert isinstance(tree, _Deep)
    pr, mid, sf = _push_deep(ops, tree, is_leaf)
    if len(pr) == 2:
        mid.cell.force()
    return pr[0], _deep_l(ops, pr[1:], mid, sf, is_leaf)


def _pop_back(ops: _AlgebraOps, tree: _Tree, is_leaf: bool) -> Tuple[_Tree, object]:
    if isinstance(tree, _Empty):
        raise IndexError("pop_back on empty tree")
    if isinstance(tree, _Single):
        return _EMPTY_SINGLETON, tree.elem
    assert isinstance(tree, _Deep)
    pr, mid, sf = _push_deep(ops, tree, is_leaf)
    if len(sf) == 2:
        mid.cell.force()
    return _deep_r(ops, pr, mid, sf[:-1], is_leaf), sf[-1]


# ---------------------------------------------------------------------------
# Concatenation: O(log min(|A|, |B|)) amortized
# ---------------------------------------------------------------------------

def _pack_nodes(ops: _AlgebraOps, items: Sequence[object], is_leaf: bool) -> Tuple[_Node, ...]:
    """Pack 2..12 items into 2- and 3-nodes in O(1)."""
    n = len(items)
    out = []
    i = 0
    while n - i > 4:
        out.append(_make_node(ops, (items[i], items[i + 1], items[i + 2]), is_leaf))
        i += 3
    rem = n - i
    if rem == 2:
        out.append(_make_node(ops, (items[i], items[i + 1]), is_leaf))
    elif rem == 3:
        out.append(_make_node(ops, (items[i], items[i + 1], items[i + 2]), is_leaf))
    elif rem == 4:
        out.append(_make_node(ops, (items[i], items[i + 1]), is_leaf))
        out.append(_make_node(ops, (items[i + 2], items[i + 3]), is_leaf))
    return tuple(out)


def _app3(ops: _AlgebraOps, left: _Tree, mid_items: Sequence[object], right: _Tree, is_leaf: bool) -> _Tree:
    if isinstance(left, _Empty):
        t = right
        for x in reversed(mid_items):
            t = _push_front(ops, x, t, is_leaf)
        return t
    if isinstance(right, _Empty):
        t = left
        for x in mid_items:
            t = _push_back(ops, t, x, is_leaf)
        return t
    if isinstance(left, _Single):
        t = right
        for x in reversed(mid_items):
            t = _push_front(ops, x, t, is_leaf)
        return _push_front(ops, left.elem, t, is_leaf)
    if isinstance(right, _Single):
        t = left
        for x in mid_items:
            t = _push_back(ops, t, x, is_leaf)
        return _push_back(ops, t, right.elem, is_leaf)

    assert isinstance(left, _Deep) and isinstance(right, _Deep)
    pr1, m1, sf1 = _push_deep(ops, left, is_leaf)
    pr2, m2, sf2 = _push_deep(ops, right, is_leaf)
    bridge = _pack_nodes(ops, (*sf1, *mid_items, *pr2), is_leaf)
    bridge_dual = _digit_dual(ops, bridge, False)
    new_mid_dual = ops.combine_dual(ops.combine_dual(m1.dual, bridge_dual), m2.dual)
    new_mid = _TaggedThunk(
        ops.id_tag,
        new_mid_dual,
        _MemoCell(
            lambda _m1=m1, _b=bridge, _m2=m2: _app3(
                ops, _force_thunk(ops, _m1), _b, _force_thunk(ops, _m2), False
            )
        ),
    )
    return _make_deep(ops, pr1, new_mid, sf2, is_leaf)


# ---------------------------------------------------------------------------
# Splitting: O(log min(i, n - i)) amortized
# ---------------------------------------------------------------------------

def _split_digit_by_index(
    ops: _AlgebraOps,
    digit: tuple,
    idx: int,
    is_leaf: bool,
) -> Tuple[tuple, object, tuple, int]:
    """Split digit at 0-based element offset `idx`.
    Returns (left_tuple, hit_item, right_tuple, offset_inside_hit_item).
    """
    acc = 0
    for j, item in enumerate(digit):
        w = 1 if is_leaf else item.dual[0]  # type: ignore[attr-defined]
        if idx < acc + w:
            return digit[:j], item, digit[j + 1:], idx - acc
        acc += w
    raise IndexError("index out of bounds in digit")


def _split_tree_by_index(
    ops: _AlgebraOps,
    tree: _Tree,
    idx: int,
    is_leaf: bool,
) -> Tuple[_Tree, object, _Tree, int]:
    """Split non-empty tree around element at 0-based leaf offset `idx`.
    Returns (left_tree, hit_item, right_tree, offset_inside_hit_item).
    """
    if isinstance(tree, _Single):
        return _EMPTY_SINGLETON, tree.elem, _EMPTY_SINGLETON, idx
    assert isinstance(tree, _Deep)
    pr, mid, sf = _push_deep(ops, tree, is_leaf)
    pr_len = len(pr) if is_leaf else sum(e.dual[0] for e in pr)  # type: ignore[attr-defined]
    if idx < pr_len:
        l_dig, x, r_dig, rem = _split_digit_by_index(ops, pr, idx, is_leaf)
        return _to_tree(ops, l_dig, is_leaf), x, _deep_l(ops, r_dig, mid, sf, is_leaf), rem
    idx_after_pr = idx - pr_len
    mid_len = mid.dual[0]
    if idx_after_pr < mid_len:
        m_tree = _force_thunk(ops, mid)
        ml, xs_node, mr, rem_node = _split_tree_by_index(ops, m_tree, idx_after_pr, False)
        unpacked = _unpack_node(ops, xs_node, is_leaf)  # type: ignore[arg-type]
        l_dig, x, r_dig, rem = _split_digit_by_index(ops, unpacked, rem_node, is_leaf)
        left_t = _deep_r(ops, pr, _value_thunk(ops, ml), l_dig, is_leaf)
        right_t = _deep_l(ops, r_dig, _value_thunk(ops, mr), sf, is_leaf)
        return left_t, x, right_t, rem
    idx_in_sf = idx_after_pr - mid_len
    l_dig, x, r_dig, rem = _split_digit_by_index(ops, sf, idx_in_sf, is_leaf)
    return _deep_r(ops, pr, mid, l_dig, is_leaf), x, _to_tree(ops, r_dig, is_leaf), rem


def _split_at(ops: _AlgebraOps, tree: _Tree, idx: int) -> Tuple[_Tree, _Tree]:
    """Split tree into (prefix of length idx, suffix of length n - idx)."""
    n = _tree_dual(ops, tree)[0]
    if idx < 0 or idx > n:
        raise IndexError(f"split index {idx} out of range [0, {n}]")
    if idx == 0:
        return _EMPTY_SINGLETON, tree
    if idx == n:
        return tree, _EMPTY_SINGLETON
    left, x, right, _ = _split_tree_by_index(ops, tree, idx, True)
    return left, _push_front(ops, x, right, True)


def _split_digit_by_pred(
    ops: _AlgebraOps,
    pred: Callable[[M], bool],
    acc: M,
    digit: tuple,
    is_leaf: bool,
) -> Tuple[tuple, object, tuple, M]:
    cur = acc
    for j, item in enumerate(digit):
        d = _elem_dual(ops, item, is_leaf)
        nxt = ops.alg.combine(cur, d[1])
        if pred(nxt):
            return digit[:j], item, digit[j + 1:], cur
        cur = nxt
    raise RuntimeError("predicate did not trigger inside digit")


def _split_tree_by_pred(
    ops: _AlgebraOps,
    pred: Callable[[M], bool],
    acc: M,
    tree: _Tree,
    is_leaf: bool,
) -> Tuple[_Tree, object, _Tree, M]:
    if isinstance(tree, _Single):
        return _EMPTY_SINGLETON, tree.elem, _EMPTY_SINGLETON, acc
    assert isinstance(tree, _Deep)
    pr, mid, sf = _push_deep(ops, tree, is_leaf)
    vpr = ops.alg.combine(acc, _digit_dual(ops, pr, is_leaf)[1])
    if pred(vpr):
        l_dig, x, r_dig, pre = _split_digit_by_pred(ops, pred, acc, pr, is_leaf)
        return _to_tree(ops, l_dig, is_leaf), x, _deep_l(ops, r_dig, mid, sf, is_leaf), pre
    vm = ops.alg.combine(vpr, mid.dual[1]) if mid.dual[0] > 0 else vpr
    if mid.dual[0] > 0 and pred(vm):
        m_tree = _force_thunk(ops, mid)
        ml, xs_node, mr, pre_node = _split_tree_by_pred(ops, pred, vpr, m_tree, False)
        unpacked = _unpack_node(ops, xs_node, is_leaf)  # type: ignore[arg-type]
        l_dig, x, r_dig, pre = _split_digit_by_pred(ops, pred, pre_node, unpacked, is_leaf)
        left_t = _deep_r(ops, pr, _value_thunk(ops, ml), l_dig, is_leaf)
        right_t = _deep_l(ops, r_dig, _value_thunk(ops, mr), sf, is_leaf)
        return left_t, x, right_t, pre
    l_dig, x, r_dig, pre = _split_digit_by_pred(ops, pred, vm, sf, is_leaf)
    return _deep_r(ops, pr, mid, l_dig, is_leaf), x, _to_tree(ops, r_dig, is_leaf), pre


# ---------------------------------------------------------------------------
# Zero-Allocation Read-Only Queries: get(i) and query_range(l, r)
# ---------------------------------------------------------------------------

def _get_in_node(ops: _AlgebraOps, node: _Node, idx: int, depth: int, acc_tag: tuple) -> object:
    """Descend a 2-3 _Node of height `depth` carrying inherited tag `acc_tag`
    with O(1) heap allocation (zero path copying).
    """
    while True:
        eff = ops.compose_tag(acc_tag, node.tag)
        if eff[0]:
            idx = node.dual[0] - 1 - idx
            eff = (False, eff[1])
        children = node.children
        if depth == 1:
            return ops.alg.act_elem(eff[1], children[idx]) if not ops.alg.is_id_action(eff[1]) else children[idx]
        # depth > 1: children are _Node instances
        acc = 0
        for ch in children:
            w = ch.dual[0]
            if idx < acc + w:
                idx -= acc
                node = ch
                acc_tag = eff
                depth -= 1
                break
            acc += w


def _get_in_tree(ops: _AlgebraOps, tree: _Tree, idx: int, depth: int, acc_tag: tuple) -> object:
    """Zero-allocation indexed lookup carrying inherited tag `acc_tag`."""
    while True:
        if isinstance(tree, _Single):
            if depth == 0:
                return ops.alg.act_elem(acc_tag[1], tree.elem) if not ops.alg.is_id_action(acc_tag[1]) else tree.elem
            return _get_in_node(ops, tree.elem, idx, depth, acc_tag)  # type: ignore[arg-type]
        assert isinstance(tree, _Deep)
        eff = ops.compose_tag(acc_tag, tree.tag)
        if eff[0]:
            idx = tree.dual[0] - 1 - idx
            eff = (False, eff[1])
        pr = tree.pr
        if depth == 0:
            pr_len = len(pr)
            if idx < pr_len:
                return ops.alg.act_elem(eff[1], pr[idx]) if not ops.alg.is_id_action(eff[1]) else pr[idx]
            idx -= pr_len
            mid_len = tree.mid.dual[0]
            if idx < mid_len:
                acc_tag = ops.compose_tag(eff, tree.mid.tag)
                tree = tree.mid.cell.force()
                depth = 1
                continue
            idx -= mid_len
            sf = tree.sf
            return ops.alg.act_elem(eff[1], sf[idx]) if not ops.alg.is_id_action(eff[1]) else sf[idx]
        # depth >= 1: pr and sf contain _Node instances of height `depth`
        acc = 0
        found = False
        for ch in pr:
            w = ch.dual[0]
            if idx < acc + w:
                return _get_in_node(ops, ch, idx - acc, depth, eff)
            acc += w
        idx -= acc
        mid_len = tree.mid.dual[0]
        if idx < mid_len:
            acc_tag = ops.compose_tag(eff, tree.mid.tag)
            tree = tree.mid.cell.force()
            depth += 1
            continue
        idx -= mid_len
        acc = 0
        for ch in tree.sf:
            w = ch.dual[0]
            if idx < acc + w:
                return _get_in_node(ops, ch, idx - acc, depth, eff)
            acc += w
        raise IndexError("index out of bounds in _get_in_tree")


def _query_node(
    ops: _AlgebraOps,
    node: _Node,
    l: int,
    r: int,
    depth: int,
    acc_tag: tuple,
) -> tuple:
    """Zero-allocation dual-measure query for range [l, r) inside a 2-3 _Node."""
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

    res = ops.empty_dual
    children = node.children
    if depth == 1:
        for j in range(max(0, l), min(len(children), r)):
            d = ops.leaf_dual(children[j])
            res = ops.combine_dual(res, ops.act_dual(eff_no_rev, d))
    else:
        pos = 0
        for ch in children:
            w = ch.dual[0]
            ch_end = pos + w
            if r > pos and l < ch_end:
                sub_l = 0 if l <= pos else l - pos
                sub_r = w if r >= ch_end else r - pos
                res = ops.combine_dual(res, _query_node(ops, ch, sub_l, sub_r, depth - 1, eff_no_rev))
            pos = ch_end

    if rev and not ops.is_comm:
        return (res[0], res[2], res[1])
    return res


def _query_digit(
    ops: _AlgebraOps,
    digit: tuple,
    l: int,
    r: int,
    depth: int,
    eff_no_rev: tuple,
) -> tuple:
    res = ops.empty_dual
    if depth == 0:
        for j in range(max(0, l), min(len(digit), r)):
            d = ops.leaf_dual(digit[j])
            res = ops.combine_dual(res, ops.act_dual(eff_no_rev, d))
        return res
    pos = 0
    for ch in digit:
        w = ch.dual[0]
        ch_end = pos + w
        if r > pos and l < ch_end:
            sub_l = 0 if l <= pos else l - pos
            sub_r = w if r >= ch_end else r - pos
            res = ops.combine_dual(res, _query_node(ops, ch, sub_l, sub_r, depth, eff_no_rev))
        pos = ch_end
    return res


def _query_tree(
    ops: _AlgebraOps,
    tree: _Tree,
    l: int,
    r: int,
    depth: int,
    acc_tag: tuple,
) -> tuple:
    """Zero-allocation dual-measure query for range [l, r) inside a _Tree."""
    if isinstance(tree, _Empty) or l >= r:
        return ops.empty_dual
    n = tree.dual[0]  # type: ignore[attr-defined]
    if l <= 0 and r >= n:
        return ops.act_dual(acc_tag, tree.dual)  # type: ignore[attr-defined]
    if isinstance(tree, _Single):
        if depth == 0:
            return ops.act_dual(acc_tag, tree.dual)
        return _query_node(ops, tree.elem, l, r, depth, acc_tag)  # type: ignore[arg-type]

    assert isinstance(tree, _Deep)
    eff = ops.compose_tag(acc_tag, tree.tag)
    rev = eff[0]
    if rev:
        l, r = n - r, n - l
        eff_no_rev = (False, eff[1])
    else:
        eff_no_rev = eff

    pr = tree.pr
    pr_len = len(pr) if depth == 0 else sum(ch.dual[0] for ch in pr)
    mid_len = tree.mid.dual[0]
    mid_end = pr_len + mid_len

    res = ops.empty_dual
    if l < pr_len:
        res = ops.combine_dual(res, _query_digit(ops, pr, l, min(r, pr_len), depth, eff_no_rev))
    if l < mid_end and r > pr_len and mid_len > 0:
        sub_l = 0 if l <= pr_len else l - pr_len
        sub_r = mid_len if r >= mid_end else r - pr_len
        if sub_l == 0 and sub_r == mid_len:
            # Whole middle covered: use cached mid.dual in O(1) WITHOUT forcing mid!
            res = ops.combine_dual(res, ops.act_dual(eff_no_rev, tree.mid.dual))
        else:
            mid_tag = ops.compose_tag(eff_no_rev, tree.mid.tag)
            mid_raw = tree.mid.cell.force()
            res = ops.combine_dual(res, _query_tree(ops, mid_raw, sub_l, sub_r, depth + 1, mid_tag))
    if r > mid_end:
        sf_l = 0 if l <= mid_end else l - mid_end
        sf_r = r - mid_end
        res = ops.combine_dual(res, _query_digit(ops, tree.sf, sf_l, sf_r, depth, eff_no_rev))

    if rev and not ops.is_comm:
        return (res[0], res[2], res[1])
    return res


def _iter_node(ops: _AlgebraOps, node: _Node, depth: int, acc_tag: tuple) -> Iterator[object]:
    eff = ops.compose_tag(acc_tag, node.tag)
    rev = eff[0]
    eff_no_rev = (False, eff[1])
    children = reversed(node.children) if rev else node.children
    if depth == 1:
        id_act = ops.alg.is_id_action(eff[1])
        for ch in children:
            yield ch if id_act else ops.alg.act_elem(eff[1], ch)
    else:
        for ch in children:
            yield from _iter_node(ops, ch, depth - 1, eff)


def _iter_tree(ops: _AlgebraOps, tree: _Tree, depth: int, acc_tag: tuple) -> Iterator[object]:
    if isinstance(tree, _Empty):
        return
    if isinstance(tree, _Single):
        if depth == 0:
            yield tree.elem if ops.alg.is_id_action(acc_tag[1]) else ops.alg.act_elem(acc_tag[1], tree.elem)
        else:
            yield from _iter_node(ops, tree.elem, depth, acc_tag)  # type: ignore[arg-type]
        return
    assert isinstance(tree, _Deep)
    eff = ops.compose_tag(acc_tag, tree.tag)
    rev = eff[0]
    eff_no_rev = (False, eff[1])
    if not rev:
        for ch in tree.pr:
            if depth == 0:
                yield ch if ops.alg.is_id_action(eff[1]) else ops.alg.act_elem(eff[1], ch)
            else:
                yield from _iter_node(ops, ch, depth, eff_no_rev)
        if tree.mid.dual[0] > 0:
            mid_tag = ops.compose_tag(eff_no_rev, tree.mid.tag)
            yield from _iter_tree(ops, tree.mid.cell.force(), depth + 1, mid_tag)
        for ch in tree.sf:
            if depth == 0:
                yield ch if ops.alg.is_id_action(eff[1]) else ops.alg.act_elem(eff[1], ch)
            else:
                yield from _iter_node(ops, ch, depth, eff_no_rev)
    else:
        for ch in reversed(tree.sf):
            if depth == 0:
                yield ch if ops.alg.is_id_action(eff[1]) else ops.alg.act_elem(eff[1], ch)
            else:
                yield from _iter_node(ops, ch, depth, (True, eff[1]))
        if tree.mid.dual[0] > 0:
            mid_tag = ops.compose_tag((True, eff[1]), tree.mid.tag)
            yield from _iter_tree(ops, tree.mid.cell.force(), depth + 1, mid_tag)
        for ch in reversed(tree.pr):
            if depth == 0:
                yield ch if ops.alg.is_id_action(eff[1]) else ops.alg.act_elem(eff[1], ch)
            else:
                yield from _iter_node(ops, ch, depth, (True, eff[1]))


# ---------------------------------------------------------------------------
# Public Immutable Persistent API
# ---------------------------------------------------------------------------

class ActedPersistentFingerTree(Generic[T, M, A]):
    """Public immutable handle to an Acted Persistent Finger Tree."""

    __slots__ = ("_ops", "_root")

    def __init__(self, ops: _AlgebraOps[T, M, A], root: _Tree) -> None:
        self._ops = ops
        self._root = root

    @classmethod
    def empty(cls, algebra: ActedMonoid[T, M, A]) -> ActedPersistentFingerTree[T, M, A]:
        return cls(_AlgebraOps(algebra), _EMPTY_SINGLETON)

    @classmethod
    def from_iterable(
        cls,
        algebra: ActedMonoid[T, M, A],
        items: Iterable[T],
    ) -> ActedPersistentFingerTree[T, M, A]:
        ops = _AlgebraOps(algebra)
        root: _Tree = _EMPTY_SINGLETON
        for x in items:
            root = _push_back(ops, root, x, True)
        return cls(ops, root)

    def __len__(self) -> int:
        return _tree_dual(self._ops, self._root)[0]

    def is_empty(self) -> bool:
        return isinstance(self._root, _Empty)

    def measure_all(self) -> M:
        """O(1) worst-case whole-sequence monoidal aggregate."""
        return _tree_dual(self._ops, self._root)[1]

    def measure_all_reverse(self) -> M:
        """O(1) worst-case whole-sequence reverse monoidal aggregate."""
        return _tree_dual(self._ops, self._root)[2]

    def peek_front(self) -> T:
        """O(1) worst-case first element."""
        return _peek_front(self._ops, self._root, True)  # type: ignore[return-value]

    def peek_back(self) -> T:
        """O(1) worst-case last element."""
        return _peek_back(self._ops, self._root, True)  # type: ignore[return-value]

    def apply_all(self, action: A) -> ActedPersistentFingerTree[T, M, A]:
        """O(1) worst-case whole-sequence monoid action (even non-invertible)."""
        return ActedPersistentFingerTree(
            self._ops,
            _act_tree(self._ops, (False, action), self._root, True),
        )

    def reverse(self) -> ActedPersistentFingerTree[T, M, A]:
        """O(1) worst-case whole-sequence structural reversal."""
        return ActedPersistentFingerTree(
            self._ops,
            _act_tree(self._ops, self._ops.rev_tag, self._root, True),
        )

    def push_front(self, x: T) -> ActedPersistentFingerTree[T, M, A]:
        """O(1) amortized persistent prepend."""
        return ActedPersistentFingerTree(self._ops, _push_front(self._ops, x, self._root, True))

    def push_back(self, x: T) -> ActedPersistentFingerTree[T, M, A]:
        """O(1) amortized persistent append."""
        return ActedPersistentFingerTree(self._ops, _push_back(self._ops, self._root, x, True))

    def pop_front(self) -> Tuple[T, ActedPersistentFingerTree[T, M, A]]:
        """O(1) amortized persistent pop from front."""
        x, rest = _pop_front(self._ops, self._root, True)
        return x, ActedPersistentFingerTree(self._ops, rest)  # type: ignore[return-value]

    def pop_back(self) -> Tuple[ActedPersistentFingerTree[T, M, A], T]:
        """O(1) amortized persistent pop from back."""
        init, x = _pop_back(self._ops, self._root, True)
        return ActedPersistentFingerTree(self._ops, init), x  # type: ignore[return-value]

    def concat(self, other: ActedPersistentFingerTree[T, M, A]) -> ActedPersistentFingerTree[T, M, A]:
        """O(log min(|self|, |other|)) amortized persistent concatenation."""
        return ActedPersistentFingerTree(
            self._ops,
            _app3(self._ops, self._root, (), other._root, True),
        )

    def split_at(self, index: int) -> Tuple[ActedPersistentFingerTree[T, M, A], ActedPersistentFingerTree[T, M, A]]:
        """O(log min(index, n - index)) amortized split into [:index] and [index:]."""
        l, r = _split_at(self._ops, self._root, index)
        return ActedPersistentFingerTree(self._ops, l), ActedPersistentFingerTree(self._ops, r)

    def split_by_predicate(
        self,
        pred: Callable[[M], bool],
    ) -> Tuple[ActedPersistentFingerTree[T, M, A], ActedPersistentFingerTree[T, M, A]]:
        """Split at the first element where monotone `pred(prefix_measure)` becomes True."""
        if isinstance(self._root, _Empty):
            return self, self
        if not pred(self.measure_all()):
            return self, ActedPersistentFingerTree(self._ops, _EMPTY_SINGLETON)
        l, x, r, _ = _split_tree_by_pred(self._ops, pred, self._ops.empty_m, self._root, True)
        return (
            ActedPersistentFingerTree(self._ops, l),
            ActedPersistentFingerTree(self._ops, _push_front(self._ops, x, r, True)),
        )

    def get(self, index: int) -> T:
        """O(log min(index, n - index)) amortized, O(1) heap-allocation lookup."""
        n = len(self)
        if index < 0:
            index += n
        if index < 0 or index >= n:
            raise IndexError(f"index {index} out of range [0, {n})")
        return _get_in_tree(self._ops, self._root, index, 0, self._ops.id_tag)  # type: ignore[return-value]

    def set(self, index: int, value: T) -> ActedPersistentFingerTree[T, M, A]:
        """O(log min(index, n - index)) amortized persistent point update."""
        n = len(self)
        if index < 0:
            index += n
        if index < 0 or index >= n:
            raise IndexError(f"index {index} out of range [0, {n})")
        left, _, right, _ = _split_tree_by_index(self._ops, self._root, index, True)
        return ActedPersistentFingerTree(
            self._ops,
            _app3(self._ops, left, (value,), right, True),
        )

    def apply_range(self, start: int, stop: int, action: A) -> ActedPersistentFingerTree[T, M, A]:
        """Apply `action` to half-open range [start, stop) in
        O(log(min(start, n - start) + 1) + log(min(stop - start, n - stop) + 1)) <= O(log n).
        """
        n = len(self)
        if start < 0 or stop > n or start > stop:
            raise IndexError(f"range [{start}, {stop}) out of bounds for length {n}")
        if start == stop or self._ops.alg.is_id_action(action):
            return self
        if start == 0 and stop == n:
            return self.apply_all(action)
        left, rest = _split_at(self._ops, self._root, start)
        mid, right = _split_at(self._ops, rest, stop - start)
        mid_acted = _act_tree(self._ops, (False, action), mid, True)
        merged = _app3(self._ops, left, (), _app3(self._ops, mid_acted, (), right, True), True)
        return ActedPersistentFingerTree(self._ops, merged)

    def reverse_range(self, start: int, stop: int) -> ActedPersistentFingerTree[T, M, A]:
        """Reverse half-open range [start, stop) in
        O(log(min(start, n - start) + 1) + log(min(stop - start, n - stop) + 1)) <= O(log n).
        """
        n = len(self)
        if start < 0 or stop > n or start > stop:
            raise IndexError(f"range [{start}, {stop}) out of bounds for length {n}")
        if stop - start <= 1:
            return self
        if start == 0 and stop == n:
            return self.reverse()
        left, rest = _split_at(self._ops, self._root, start)
        mid, right = _split_at(self._ops, rest, stop - start)
        mid_rev = _act_tree(self._ops, self._ops.rev_tag, mid, True)
        merged = _app3(self._ops, left, (), _app3(self._ops, mid_rev, (), right, True), True)
        return ActedPersistentFingerTree(self._ops, merged)

    def query_range(self, start: int, stop: int) -> M:
        """Zero-allocation monoidal range query over [start, stop) in O(log n)
        (finger-localized near endpoints).
        """
        n = len(self)
        if start < 0 or stop > n or start > stop:
            raise IndexError(f"range [{start}, {stop}) out of bounds for length {n}")
        if start == stop:
            return self._ops.empty_m
        if start == 0 and stop == n:
            return self.measure_all()
        return _query_tree(self._ops, self._root, start, stop, 0, self._ops.id_tag)[1]

    def query_range_dual(self, start: int, stop: int) -> Tuple[M, M]:
        """Zero-allocation (forward, backward) measure query over [start, stop)."""
        n = len(self)
        if start < 0 or stop > n or start > stop:
            raise IndexError(f"range [{start}, {stop}) out of bounds for length {n}")
        if start == stop:
            return self._ops.empty_m, self._ops.empty_m
        d = _query_tree(self._ops, self._root, start, stop, 0, self._ops.id_tag)
        return d[1], d[2]

    def __iter__(self) -> Iterator[T]:
        return _iter_tree(self._ops, self._root, 0, self._ops.id_tag)  # type: ignore[return-value]

    def to_list(self) -> list[T]:
        return list(self)
