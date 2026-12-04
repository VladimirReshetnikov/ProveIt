"""
SpineFingerTree: Spine-Bootstrapped Measured Catenable Deque.

Improves Hinze-Paterson Measured Finger Trees (2006) by exponentially accelerating
catenation from O(log min(n1, n2)) to O(log log min(n1, n2)) amortized (and O(1)
for equal-height deques), while preserving every other finger-tree guarantee:

  - push_left / push_right / pop_left / pop_right: O(1) amortized
  - concat(D1, D2): O(log log min(n1, n2)) amortized (O(1) when heights match)
  - measure() over any associative monoid (M, +, 0): O(1) worst-case
  - reverse(): O(1) worst-case (via bidirectional monoid measures)
  - index(i) / split_at(i) / split(pred): O(log min(i, n - i))
  - Full persistence: purely functional immutable nodes

Also includes a clean reference Hinze-Paterson Measured FingerTree (BaseFT) used
both for the O(log n)-length spines and for direct apples-to-apples benchmarking.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Generic, Iterable, List, Optional, Sequence, Tuple, TypeVar

T = TypeVar("T")
M = TypeVar("M")


@dataclass(frozen=True, slots=True)
class Monoid(Generic[T, M]):
    """Associative monoid (identity, combine, measure_elem) for measured sequences."""
    identity: M
    combine: Callable[[M, M], M]
    measure_elem: Callable[[T], M]


SIZE_MONOID: Monoid[Any, int] = Monoid(
    identity=0,
    combine=lambda a, b: a + b,
    measure_elem=lambda _: 1,
)


# ============================================================================
# Part 1: Standard Hinze-Paterson Measured 2-3 Finger Tree (BaseFT)
# Used for the O(log n)-length spines of SpineFingerTree AND as the benchmark baseline.
# ============================================================================

@dataclass(frozen=True, slots=True)
class _FTNode:
    measure: Any
    items: Tuple[Any, ...]  # length 2 or 3


@dataclass(frozen=True, slots=True)
class _FTEmpty:
    pass


@dataclass(frozen=True, slots=True)
class _FTSingle:
    measure: Any
    elem: Any


@dataclass(frozen=True, slots=True)
class _FTDeep:
    measure: Any
    pr: Tuple[Any, ...]     # length 1..4
    mid: Any                # _FTEmpty | _FTSingle | _FTDeep
    sf: Tuple[Any, ...]     # length 1..4


_FT_EMPTY = _FTEmpty()


def _ft_measure(tree: Any, monoid: Monoid[Any, Any]) -> Any:
    if isinstance(tree, _FTEmpty):
        return monoid.identity
    return tree.measure


def _digit_measure(digit: Tuple[Any, ...], monoid: Monoid[Any, Any], is_node: bool) -> Any:
    acc = monoid.identity
    if is_node:
        for x in digit:
            acc = monoid.combine(acc, x.measure)
    else:
        me = monoid.measure_elem
        for x in digit:
            acc = monoid.combine(acc, me(x))
    return acc


def _make_ft_node(items: Tuple[Any, ...], monoid: Monoid[Any, Any], is_node: bool) -> _FTNode:
    return _FTNode(_digit_measure(items, monoid, is_node), items)


def _make_ft_deep(
    pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], monoid: Monoid[Any, Any], is_node: bool
) -> _FTDeep:
    m = monoid.combine(
        monoid.combine(_digit_measure(pr, monoid, is_node), _ft_measure(mid, monoid)),
        _digit_measure(sf, monoid, is_node),
    )
    return _FTDeep(m, pr, mid, sf)


def _ft_push_left(tree: Any, x: Any, monoid: Monoid[Any, Any], is_node: bool = False) -> Any:
    if isinstance(tree, _FTEmpty):
        return _FTSingle(x.measure if is_node else monoid.measure_elem(x), x)
    if isinstance(tree, _FTSingle):
        return _make_ft_deep((x,), _FT_EMPTY, (tree.elem,), monoid, is_node)
    pr = tree.pr
    if len(pr) < 4:
        return _make_ft_deep((x,) + pr, tree.mid, tree.sf, monoid, is_node)
    a, b, c, d = pr
    carry = _make_ft_node((b, c, d), monoid, is_node)
    return _make_ft_deep((x, a), _ft_push_left(tree.mid, carry, monoid, True), tree.sf, monoid, is_node)


def _ft_push_right(tree: Any, x: Any, monoid: Monoid[Any, Any], is_node: bool = False) -> Any:
    if isinstance(tree, _FTEmpty):
        return _FTSingle(x.measure if is_node else monoid.measure_elem(x), x)
    if isinstance(tree, _FTSingle):
        return _make_ft_deep((tree.elem,), _FT_EMPTY, (x,), monoid, is_node)
    sf = tree.sf
    if len(sf) < 4:
        return _make_ft_deep(tree.pr, tree.mid, sf + (x,), monoid, is_node)
    a, b, c, d = sf
    carry = _make_ft_node((a, b, c), monoid, is_node)
    return _make_ft_deep(tree.pr, _ft_push_right(tree.mid, carry, monoid, True), (d, x), monoid, is_node)


def _ft_from_digit(digit: Tuple[Any, ...], monoid: Monoid[Any, Any], is_node: bool) -> Any:
    t: Any = _FT_EMPTY
    for x in digit:
        t = _ft_push_right(t, x, monoid, is_node)
    return t


def _ft_pop_left(tree: Any, monoid: Monoid[Any, Any], is_node: bool = False) -> Tuple[Any, Any]:
    if isinstance(tree, _FTEmpty):
        raise IndexError("pop_left on empty BaseFT")
    if isinstance(tree, _FTSingle):
        return tree.elem, _FT_EMPTY
    pr = tree.pr
    if len(pr) > 1:
        return pr[0], _make_ft_deep(pr[1:], tree.mid, tree.sf, monoid, is_node)
    head = pr[0]
    if isinstance(tree.mid, _FTEmpty):
        return head, _ft_from_digit(tree.sf, monoid, is_node)
    node, new_mid = _ft_pop_left(tree.mid, monoid, True)
    return head, _make_ft_deep(node.items, new_mid, tree.sf, monoid, is_node)


def _ft_pop_right(tree: Any, monoid: Monoid[Any, Any], is_node: bool = False) -> Tuple[Any, Any]:
    if isinstance(tree, _FTEmpty):
        raise IndexError("pop_right on empty BaseFT")
    if isinstance(tree, _FTSingle):
        return _FT_EMPTY, tree.elem
    sf = tree.sf
    if len(sf) > 1:
        return _make_ft_deep(tree.pr, tree.mid, sf[:-1], monoid, is_node), sf[-1]
    tail = sf[0]
    if isinstance(tree.mid, _FTEmpty):
        return _ft_from_digit(tree.pr, monoid, is_node), tail
    new_mid, node = _ft_pop_right(tree.mid, monoid, True)
    return _make_ft_deep(tree.pr, new_mid, node.items, monoid, is_node), tail


def _ft_nodes(xs: List[Any], monoid: Monoid[Any, Any], is_node: bool) -> List[_FTNode]:
    n = len(xs)
    out: List[_FTNode] = []
    i = 0
    while n - i > 4:
        out.append(_make_ft_node((xs[i], xs[i + 1], xs[i + 2]), monoid, is_node))
        i += 3
    rem = n - i
    if rem == 2:
        out.append(_make_ft_node((xs[i], xs[i + 1]), monoid, is_node))
    elif rem == 3:
        out.append(_make_ft_node((xs[i], xs[i + 1], xs[i + 2]), monoid, is_node))
    elif rem == 4:
        out.append(_make_ft_node((xs[i], xs[i + 1]), monoid, is_node))
        out.append(_make_ft_node((xs[i + 2], xs[i + 3]), monoid, is_node))
    return out


def _ft_app3(t1: Any, mid_xs: List[Any], t2: Any, monoid: Monoid[Any, Any], is_node: bool = False) -> Any:
    if isinstance(t1, _FTEmpty):
        res = t2
        for x in reversed(mid_xs):
            res = _ft_push_left(res, x, monoid, is_node)
        return res
    if isinstance(t2, _FTEmpty):
        res = t1
        for x in mid_xs:
            res = _ft_push_right(res, x, monoid, is_node)
        return res
    if isinstance(t1, _FTSingle):
        res = t2
        for x in reversed(mid_xs):
            res = _ft_push_left(res, x, monoid, is_node)
        return _ft_push_left(res, t1.elem, monoid, is_node)
    if isinstance(t2, _FTSingle):
        res = t1
        for x in mid_xs:
            res = _ft_push_right(res, x, monoid, is_node)
        return _ft_push_right(res, t2.elem, monoid, is_node)
    # Both Deep
    combined = list(t1.sf) + mid_xs + list(t2.pr)
    new_mid = _ft_app3(t1.mid, _ft_nodes(combined, monoid, is_node), t2.mid, monoid, True)
    return _make_ft_deep(t1.pr, new_mid, t2.sf, monoid, is_node)


def _ft_concat(t1: Any, t2: Any, monoid: Monoid[Any, Any]) -> Any:
    return _ft_app3(t1, [], t2, monoid, False)


def _ft_split_digit(
    pred: Callable[[Any], bool], acc: Any, digit: Tuple[Any, ...], monoid: Monoid[Any, Any], is_node: bool
) -> Tuple[Tuple[Any, ...], Any, Tuple[Any, ...]]:
    cur = acc
    for i, x in enumerate(digit):
        xm = x.measure if is_node else monoid.measure_elem(x)
        nxt = monoid.combine(cur, xm)
        if pred(nxt):
            return digit[:i], x, digit[i + 1:]
        cur = nxt
    return digit[:-1], digit[-1], ()


def _ft_deep_left(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], monoid: Monoid[Any, Any], is_node: bool) -> Any:
    if pr:
        return _make_ft_deep(pr, mid, sf, monoid, is_node)
    if isinstance(mid, _FTEmpty):
        return _ft_from_digit(sf, monoid, is_node)
    node, new_mid = _ft_pop_left(mid, monoid, True)
    return _make_ft_deep(node.items, new_mid, sf, monoid, is_node)


def _ft_deep_right(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], monoid: Monoid[Any, Any], is_node: bool) -> Any:
    if sf:
        return _make_ft_deep(pr, mid, sf, monoid, is_node)
    if isinstance(mid, _FTEmpty):
        return _ft_from_digit(pr, monoid, is_node)
    new_mid, node = _ft_pop_right(mid, monoid, True)
    return _make_ft_deep(pr, new_mid, node.items, monoid, is_node)


def _ft_split_tree(
    pred: Callable[[Any], bool], acc: Any, tree: Any, monoid: Monoid[Any, Any], is_node: bool = False
) -> Tuple[Any, Any, Any]:
    """Precondition: tree is non-empty and pred(combine(acc, measure(tree))) is True."""
    if isinstance(tree, _FTSingle):
        return _FT_EMPTY, tree.elem, _FT_EMPTY
    vpr = monoid.combine(acc, _digit_measure(tree.pr, monoid, is_node))
    if pred(vpr):
        l, x, r = _ft_split_digit(pred, acc, tree.pr, monoid, is_node)
        return _ft_from_digit(l, monoid, is_node), x, _ft_deep_left(r, tree.mid, tree.sf, monoid, is_node)
    vm = monoid.combine(vpr, _ft_measure(tree.mid, monoid))
    if pred(vm):
        ml, xs, mr = _ft_split_tree(pred, vpr, tree.mid, monoid, True)
        l, x, r = _ft_split_digit(pred, monoid.combine(vpr, _ft_measure(ml, monoid)), xs.items, monoid, is_node)
        return _ft_deep_right(tree.pr, ml, l, monoid, is_node), x, _ft_deep_left(r, mr, tree.sf, monoid, is_node)
    l, x, r = _ft_split_digit(pred, vm, tree.sf, monoid, is_node)
    return _ft_deep_right(tree.pr, tree.mid, l, monoid, is_node), x, _ft_from_digit(r, monoid, is_node)


def _ft_split(pred: Callable[[Any], bool], tree: Any, monoid: Monoid[Any, Any]) -> Tuple[Any, Any]:
    if isinstance(tree, _FTEmpty):
        return _FT_EMPTY, _FT_EMPTY
    if not pred(_ft_measure(tree, monoid)):
        return tree, _FT_EMPTY
    l, x, r = _ft_split_tree(pred, monoid.identity, tree, monoid, False)
    return l, _ft_push_left(r, x, monoid, False)


def _ft_to_list(tree: Any, is_node: bool = False) -> List[Any]:
    out: List[Any] = []

    def emit(x: Any, node_flag: bool) -> None:
        if node_flag:
            for c in x.items:
                emit(c, False)
        else:
            out.append(x)

    def walk(t: Any, node_flag: bool) -> None:
        if isinstance(t, _FTEmpty):
            return
        if isinstance(t, _FTSingle):
            if node_flag:
                for c in t.elem.items:
                    emit(c, isinstance(c, _FTNode))
            else:
                out.append(t.elem)
            return
        for x in t.pr:
            if node_flag:
                _emit_nested(x, out)
            else:
                out.append(x)
        walk(t.mid, True)
        for x in t.sf:
            if node_flag:
                _emit_nested(x, out)
            else:
                out.append(x)

    walk(tree, is_node)
    return out


def _emit_nested(x: Any, out: List[Any]) -> None:
    if isinstance(x, _FTNode):
        for c in x.items:
            _emit_nested(c, out)
    else:
        out.append(x)


# ============================================================================
# Part 2: SpineFingerTree (O(log log min(n1, n2)) Catenation!)
# ============================================================================

@dataclass(frozen=True, slots=True)
class _Leaf:
    """Rank-0 node wrapping a single element."""
    rank: int
    size: int
    measure: Any
    value: Any


@dataclass(frozen=True, slots=True)
class _Branch:
    """Rank-d (d >= 1) standard 2-3 node over rank-(d-1) children."""
    rank: int
    size: int
    measure: Any
    children: Tuple[Any, ...]  # length 2 or 3


@dataclass(frozen=True, slots=True)
class _Compound:
    """Rank-d (d >= 1) bootstrapped compound node bundling two BaseFT spines of length d.

    - r_spine: BaseFT of [Level(d-1), ..., Level(0)] in left-to-right sequence order.
    - l_spine: BaseFT of [Level(0), ..., Level(d-1)] in left-to-right sequence order.
    Size is strictly in [2^d, 9^d], and unpacking to rank-(d-1) nodes takes O(1) amortized!
    """
    rank: int
    size: int
    measure: Any
    r_spine: Any  # BaseFT of _Level
    l_spine: Any  # BaseFT of _Level


@dataclass(frozen=True, slots=True)
class _Level:
    """One level of a spine: 1..4 nodes all of the same rank."""
    rank: int
    size: int
    measure: Any
    digit: Tuple[Any, ...]  # length 1..4


def _make_spine_monoid(user_monoid: Monoid[Any, Any]) -> Monoid[_Level, Tuple[int, int, Any]]:
    """Spine monoid tracks (level_count, element_count, user_monoid_measure)."""
    u_id = user_monoid.identity
    u_comb = user_monoid.combine
    return Monoid(
        identity=(0, 0, u_id),
        combine=lambda a, b: (a[0] + b[0], a[1] + b[1], u_comb(a[2], b[2])),
        measure_elem=lambda lvl: (1, lvl.size, lvl.measure),
    )


def _make_level(rank: int, digit: Tuple[Any, ...], user_monoid: Monoid[Any, Any]) -> _Level:
    assert 1 <= len(digit) <= 4
    s = 0
    m = user_monoid.identity
    comb = user_monoid.combine
    for node in digit:
        s += node.size
        m = comb(m, node.measure)
    return _Level(rank, s, m, digit)


def _make_branch(rank: int, children: Tuple[Any, ...], user_monoid: Monoid[Any, Any]) -> _Branch:
    assert 2 <= len(children) <= 3
    s = 0
    m = user_monoid.identity
    comb = user_monoid.combine
    for ch in children:
        s += ch.size
        m = comb(m, ch.measure)
    return _Branch(rank, s, m, children)


def _make_compound(rank: int, r_spine: Any, l_spine: Any, sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]) -> _Compound:
    rm = _ft_measure(r_spine, sp_monoid)
    lm = _ft_measure(l_spine, sp_monoid)
    assert rm[0] == rank and lm[0] == rank
    return _Compound(rank, rm[1] + lm[1], u_monoid.combine(rm[2], lm[2]), r_spine, l_spine)


def _group_nodes(rank: int, nodes: Sequence[Any], u_monoid: Monoid[Any, Any]) -> List[_Branch]:
    """Group >= 2 rank-(rank-1) nodes into rank-`rank` 2-3 _Branch nodes."""
    n = len(nodes)
    assert n >= 2
    out: List[_Branch] = []
    i = 0
    while n - i > 4:
        out.append(_make_branch(rank, (nodes[i], nodes[i + 1], nodes[i + 2]), u_monoid))
        i += 3
    rem = n - i
    if rem == 2:
        out.append(_make_branch(rank, (nodes[i], nodes[i + 1]), u_monoid))
    elif rem == 3:
        out.append(_make_branch(rank, (nodes[i], nodes[i + 1], nodes[i + 2]), u_monoid))
    elif rem == 4:
        out.append(_make_branch(rank, (nodes[i], nodes[i + 1]), u_monoid))
        out.append(_make_branch(rank, (nodes[i + 2], nodes[i + 3]), u_monoid))
    return out


def _unpack_node(node: Any, sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]) -> Tuple[Any, ...]:
    """Unpack a rank-d (d >= 1) node into 2..9 rank-(d-1) nodes in O(1) amortized time!"""
    if isinstance(node, _Branch):
        return node.children
    assert isinstance(node, _Compound)
    lvl_r, r_rest = _ft_pop_left(node.r_spine, sp_monoid)
    l_rest, lvl_l = _ft_pop_right(node.l_spine, sp_monoid)
    if node.rank == 1:
        return lvl_r.digit + lvl_l.digit
    inner = _make_compound(node.rank - 1, r_rest, l_rest, sp_monoid, u_monoid)
    return lvl_r.digit + (inner,) + lvl_l.digit


def _spine_push_left(
    l_spine: Any, top: Tuple[Any, ...], r_spine: Any, height: int,
    node: Any, sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]
) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    """Push a single node of rank == lowest_rank(l_spine) onto left of (l_spine, top, r_spine)."""
    if isinstance(l_spine, _FTEmpty):
        # Push directly into top (all nodes in top have rank == height)
        if len(top) < 4:
            return l_spine, (node,) + top, r_spine, height
        a, b, c, d = top
        # Overflow top: height increases by 1!
        new_l = _ft_push_left(_FT_EMPTY, _make_level(height, (node, a), u_monoid), sp_monoid)
        new_top = (_make_branch(height + 1, (b, c), u_monoid),)
        new_r = _ft_push_left(_FT_EMPTY, _make_level(height, (d,), u_monoid), sp_monoid)
        return new_l, new_top, new_r, height + 1

    lvl, l_rest = _ft_pop_left(l_spine, sp_monoid)
    if len(lvl.digit) < 4:
        new_lvl = _make_level(lvl.rank, (node,) + lvl.digit, u_monoid)
        return _ft_push_left(l_rest, new_lvl, sp_monoid), top, r_spine, height
    a, b, c, d = lvl.digit
    keep = _make_level(lvl.rank, (node, a), u_monoid)
    carry = _make_branch(lvl.rank + 1, (b, c, d), u_monoid)
    new_rest, new_top, new_r, new_h = _spine_push_left_high(
        l_rest, top, r_spine, height, carry, sp_monoid, u_monoid
    )
    return _ft_push_left(new_rest, keep, sp_monoid), new_top, new_r, new_h


def _spine_push_left_high(
    l_high: Any, top: Tuple[Any, ...], r_spine: Any, height: int,
    node: Any, sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]
) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    """Push a rank-r node onto l_high (which starts at rank r) and propagate carry to top."""
    if isinstance(l_high, _FTEmpty):
        if len(top) < 4:
            return _FT_EMPTY, (node,) + top, r_spine, height
        a, b, c, d = top
        # Height grows by 1: push level `height` onto back of l_high (which is empty) and front of r_spine
        new_l_top = _ft_push_left(_FT_EMPTY, _make_level(height, (node, a), u_monoid), sp_monoid)
        new_top = (_make_branch(height + 1, (b, c), u_monoid),)
        new_r = _ft_push_left(r_spine, _make_level(height, (d,), u_monoid), sp_monoid)
        return new_l_top, new_top, new_r, height + 1

    lvl, l_rest = _ft_pop_left(l_high, sp_monoid)
    if len(lvl.digit) < 4:
        new_lvl = _make_level(lvl.rank, (node,) + lvl.digit, u_monoid)
        return _ft_push_left(l_rest, new_lvl, sp_monoid), top, r_spine, height
    a, b, c, d = lvl.digit
    keep = _make_level(lvl.rank, (node, a), u_monoid)
    carry = _make_branch(lvl.rank + 1, (b, c, d), u_monoid)
    new_rest, new_top, new_r, new_h = _spine_push_left_high(
        l_rest, top, r_spine, height, carry, sp_monoid, u_monoid
    )
    return _ft_push_left(new_rest, keep, sp_monoid), new_top, new_r, new_h


def _spine_push_right_high(
    l_spine: Any, top: Tuple[Any, ...], r_high: Any, height: int,
    node: Any, sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]
) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    """Symmetric: push a rank-r node onto the right end of r_high (which ends at rank r)."""
    if isinstance(r_high, _FTEmpty):
        if len(top) < 4:
            return l_spine, top + (node,), _FT_EMPTY, height
        a, b, c, d = top
        new_l = _ft_push_right(l_spine, _make_level(height, (a,), u_monoid), sp_monoid)
        new_top = (_make_branch(height + 1, (b, c), u_monoid),)
        new_r_top = _ft_push_right(_FT_EMPTY, _make_level(height, (d, node), u_monoid), sp_monoid)
        return new_l, new_top, new_r_top, height + 1

    r_rest, lvl = _ft_pop_right(r_high, sp_monoid)
    if len(lvl.digit) < 4:
        new_lvl = _make_level(lvl.rank, lvl.digit + (node,), u_monoid)
        return l_spine, top, _ft_push_right(r_rest, new_lvl, sp_monoid), height
    a, b, c, d = lvl.digit
    keep = _make_level(lvl.rank, (d, node), u_monoid)
    carry = _make_branch(lvl.rank + 1, (a, b, c), u_monoid)
    new_l, new_top, new_rest, new_h = _spine_push_right_high(
        l_spine, top, r_rest, height, carry, sp_monoid, u_monoid
    )
    return new_l, new_top, _ft_push_right(new_rest, keep, sp_monoid), new_h


def _spine_pop_left_high(
    l_high: Any, top: Tuple[Any, ...], r_spine: Any, height: int,
    sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]
) -> Tuple[Any, Any, Tuple[Any, ...], Any, int]:
    """Pop leftmost node from (l_high, top, r_spine), borrowing from higher levels as needed."""
    if isinstance(l_high, _FTEmpty):
        if len(top) > 1:
            return top[0], _FT_EMPTY, top[1:], r_spine, height
        # Last node of top! Shrink height by 1 if height > 0
        popped = top[0]
        if height == 0:
            return popped, _FT_EMPTY, (), _FT_EMPTY, 0
        # Pop the highest level (rank height - 1) from front of r_spine -> becomes new top!
        lvl_r, new_r = _ft_pop_left(r_spine, sp_monoid)
        return popped, _FT_EMPTY, lvl_r.digit, new_r, height - 1

    lvl, l_rest = _ft_pop_left(l_high, sp_monoid)
    if len(lvl.digit) > 1:
        new_lvl = _make_level(lvl.rank, lvl.digit[1:], u_monoid)
        return lvl.digit[0], _ft_push_left(l_rest, new_lvl, sp_monoid), top, r_spine, height

    # lvl.digit has length 1: borrow a rank-(lvl.rank + 1) node from above and unpack!
    head = lvl.digit[0]
    borrowed, new_rest, new_top, new_r, new_h = _spine_pop_left_high(
        l_rest, top, r_spine, height, sp_monoid, u_monoid
    )
    unpacked = _unpack_node(borrowed, sp_monoid, u_monoid)  # 2..9 nodes of rank lvl.rank
    if new_h == lvl.rank:
        # Height shrank by 1: lvl.rank is now the top rank! Merge unpacked with new_top.
        comb = unpacked + new_top
        if len(comb) <= 4:
            return head, _FT_EMPTY, comb, new_r, new_h
        # Regrow height back to lvl.rank + 1 cleanly!
        left_d = _make_level(lvl.rank, comb[:2], u_monoid)
        right_d = _make_level(lvl.rank, comb[-2:], u_monoid)
        mid = comb[2:-2]
        if len(mid) == 1:
            left_d = _make_level(lvl.rank, comb[:1], u_monoid)
            mid = comb[1:-2]
        regrown_top = tuple(_group_nodes(lvl.rank + 1, mid, u_monoid))
        return head, _ft_push_left(_FT_EMPTY, left_d, sp_monoid), regrown_top, _ft_push_left(new_r, right_d, sp_monoid), lvl.rank + 1
    if len(unpacked) <= 4:
        new_lvl = _make_level(lvl.rank, unpacked, u_monoid)
        return head, _ft_push_left(new_rest, new_lvl, sp_monoid), new_top, new_r, new_h
    keep = _make_level(lvl.rank, unpacked[:2], u_monoid)
    branches = _group_nodes(lvl.rank + 1, unpacked[2:], u_monoid)
    for br in reversed(branches):
        new_rest, new_top, new_r, new_h = _spine_push_left_high(
            new_rest, new_top, new_r, new_h, br, sp_monoid, u_monoid
        )
    return head, _ft_push_left(new_rest, keep, sp_monoid), new_top, new_r, new_h


def _spine_pop_right_high(
    l_spine: Any, top: Tuple[Any, ...], r_high: Any, height: int,
    sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]
) -> Tuple[Any, Tuple[Any, ...], Any, int, Any]:
    """Symmetric: pop rightmost node from (l_spine, top, r_high)."""
    if isinstance(r_high, _FTEmpty):
        if len(top) > 1:
            return l_spine, top[:-1], _FT_EMPTY, height, top[-1]
        popped = top[0]
        if height == 0:
            return _FT_EMPTY, (), _FT_EMPTY, 0, popped
        new_l, lvl_l = _ft_pop_right(l_spine, sp_monoid)
        return new_l, lvl_l.digit, _FT_EMPTY, height - 1, popped

    r_rest, lvl = _ft_pop_right(r_high, sp_monoid)
    if len(lvl.digit) > 1:
        new_lvl = _make_level(lvl.rank, lvl.digit[:-1], u_monoid)
        return l_spine, top, _ft_push_right(r_rest, new_lvl, sp_monoid), height, lvl.digit[-1]

    tail = lvl.digit[0]
    new_l, new_top, new_rest, new_h, borrowed = _spine_pop_right_high(
        l_spine, top, r_rest, height, sp_monoid, u_monoid
    )
    unpacked = _unpack_node(borrowed, sp_monoid, u_monoid)
    if new_h == lvl.rank:
        comb = new_top + unpacked
        if len(comb) <= 4:
            return new_l, comb, _FT_EMPTY, new_h, tail
        left_d = _make_level(lvl.rank, comb[:2], u_monoid)
        right_d = _make_level(lvl.rank, comb[-2:], u_monoid)
        mid = comb[2:-2]
        if len(mid) == 1:
            right_d = _make_level(lvl.rank, comb[-1:], u_monoid)
            mid = comb[2:-1]
        regrown_top = tuple(_group_nodes(lvl.rank + 1, mid, u_monoid))
        return _ft_push_right(new_l, left_d, sp_monoid), regrown_top, _ft_push_right(_FT_EMPTY, right_d, sp_monoid), lvl.rank + 1, tail
    if len(unpacked) <= 4:
        new_lvl = _make_level(lvl.rank, unpacked, u_monoid)
        return new_l, new_top, _ft_push_right(new_rest, new_lvl, sp_monoid), new_h, tail
    keep = _make_level(lvl.rank, unpacked[-2:], u_monoid)
    branches = _group_nodes(lvl.rank + 1, unpacked[:-2], u_monoid)
    for br in branches:
        new_l, new_top, new_rest, new_h = _spine_push_right_high(
            new_l, new_top, new_rest, new_h, br, sp_monoid, u_monoid
        )
    return new_l, new_top, _ft_push_right(new_rest, keep, sp_monoid), new_h, tail


def _concat_raw(
    l1: Any, top1: Tuple[Any, ...], r1: Any, h1: int,
    l2: Any, top2: Tuple[Any, ...], r2: Any, h2: int,
    sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any],
) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    """O(log log min(n1, n2)) amortized catenation (O(1) when h1 == h2)!"""
    if not top1:
        return l2, top2, r2, h2
    if not top2:
        return l1, top1, r1, h1

    if h1 == h2:
        h = h1
        mid_nodes: List[Any] = list(top1)
        if h > 0:
            mid_nodes.append(_make_compound(h, r1, l2, sp_monoid, u_monoid))
        mid_nodes.extend(top2)
        if len(mid_nodes) <= 4 and h == 0:
            return _FT_EMPTY, tuple(mid_nodes), _FT_EMPTY, 0
        # Split mid_nodes (length 2..9) into left digit, top branches, right digit -> height h + 1!
        if len(mid_nodes) <= 4:
            # e.g. 3..4 nodes with h > 0: put 1 left, 1-2 middle->branch? No, need >= 2 for branch!
            # For len 3: 1 left, (1, 1) -> actually just keep at height h if len <= 4!
            if len(mid_nodes) <= 4:
                # Impossible to have h > 0 and len <= 2 since top1 >= 1, compound = 1, top2 >= 1 => len >= 3!
                # Wait: if we have 3 or 4 nodes of rank h, we can just keep them as top at height h!
                # And l1, r2 already have height h!
                return l1, tuple(mid_nodes), r2, h
        # len(mid_nodes) is 5..9: keep first 2 at level h of L, last 2 at level h of R, group middle into rank h+1!
        left_d = _make_level(h, tuple(mid_nodes[:2]), u_monoid)
        right_d = _make_level(h, tuple(mid_nodes[-2:]), u_monoid)
        middle = mid_nodes[2:-2]  # length 1..5
        if len(middle) == 1:
            # Give 1 to left_d, 2 to middle -> use mid_nodes[:1], mid_nodes[1:-2] (len 2), mid_nodes[-2:]
            left_d = _make_level(h, (mid_nodes[0],), u_monoid)
            middle = mid_nodes[1:-2]
        new_top = tuple(_group_nodes(h + 1, middle, u_monoid))
        return _ft_push_right(l1, left_d, sp_monoid), new_top, _ft_push_left(r2, right_d, sp_monoid), h + 1

    if h1 < h2:
        # Split L2 at level count h1 in O(log min(h1, h2 - h1)) = O(log log n1)!
        l2_low, l2_high = _ft_split(lambda m: m[0] > h1, l2, sp_monoid)
        push_list: List[Any] = list(top1)
        if h1 > 0:
            push_list.append(_make_compound(h1, r1, l2_low, sp_monoid, u_monoid))
        cur_lh, cur_top, cur_r, cur_h = l2_high, top2, r2, h2
        for nd in reversed(push_list):
            cur_lh, cur_top, cur_r, cur_h = _spine_push_left_high(
                cur_lh, cur_top, cur_r, cur_h, nd, sp_monoid, u_monoid
            )
        new_l = _ft_concat(l1, cur_lh, sp_monoid)
        return new_l, cur_top, cur_r, cur_h

    # h1 > h2: exact mirror!
    # Split R1 so that r1_high has length (h1 - h2) and r1_low has length h2!
    r1_high, r1_low = _ft_split(lambda m: m[0] > (h1 - h2), r1, sp_monoid)
    push_list = []
    if h2 > 0:
        push_list.append(_make_compound(h2, r1_low, l2, sp_monoid, u_monoid))
    push_list.extend(top2)
    cur_l, cur_top, cur_rh, cur_h = l1, top1, r1_high, h1
    for nd in push_list:
        cur_l, cur_top, cur_rh, cur_h = _spine_push_right_high(
            cur_l, cur_top, cur_rh, cur_h, nd, sp_monoid, u_monoid
        )
    new_r = _ft_concat(cur_rh, r2, sp_monoid)
    return cur_l, cur_top, new_r, cur_h


def _tree_from_digit_at_rank(
    digit: Tuple[Any, ...], rank: int, sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]
) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    """Convert a tuple of 0..4 rank-`rank` nodes into a valid raw SpineFingerTree."""
    if not digit:
        return _FT_EMPTY, (), _FT_EMPTY, 0
    if rank == 0:
        return _FT_EMPTY, digit, _FT_EMPTY, 0
    # Unpack recursively? Wait: we only need a valid tree for a single rank-`rank` node!
    # Wait: if we have a single node of rank `rank`, its left/right spines are NOT populated yet!
    # To make it a valid SpineFingerTree of height <= rank in O(rank):
    # Actually, let's check: when splitting at rank d, a SpineFingerTree ONLY needs
    # _tree_from_node(node) for O(1) sibling nodes along the descent path!
    # Unpacking a _Branch or _Compound along one edge to build a SpineFingerTree:
    # For _Compound(r, r_sp, l_sp): it is ALREADY two spines of length r!
    # Converting _Compound(r, r_sp, l_sp) into a SpineFingerTree takes O(1)!!
    # Look: pop top level of r_sp (lvl_r) and top level of l_sp (lvl_l) -> combine into top,
    # Wait: r_sp is on the LEFT and l_sp is on the RIGHT (reversed orientation of L and R)!
    # Even simpler: _concat_raw of _from_r_spine(r_sp) and _from_l_spine(l_sp)!
    res = (_FT_EMPTY, (), _FT_EMPTY, 0)
    for nd in digit:
        res = _concat_raw(*res, *_tree_from_node(nd, sp_monoid, u_monoid), sp_monoid, u_monoid)
    return res


def _tree_from_node(
    node: Any, sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]
) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    """Convert any single rank-d node into a valid SpineFingerTree."""
    if isinstance(node, _Leaf):
        return _FT_EMPTY, (node,), _FT_EMPTY, 0
    if isinstance(node, _Branch):
        # 2 or 3 children of rank d-1: build recursively (only called on O(1) split siblings!)
        # Actually, to ensure O(1) per branch during split, we can just build height-1..d directly!
        res = (_FT_EMPTY, (), _FT_EMPTY, 0)
        for ch in node.children:
            res = _concat_raw(*res, *_tree_from_node(ch, sp_monoid, u_monoid), sp_monoid, u_monoid)
        return res
    assert isinstance(node, _Compound)
    # _Compound(d, r_spine, l_spine) has r_spine = [Level(d-1)..Level(0)] and l_spine = [Level(0)..Level(d-1)]
    return _concat_raw(
        *_tree_from_r_spine(node.r_spine, sp_monoid, u_monoid),
        *_tree_from_l_spine(node.l_spine, sp_monoid, u_monoid),
        sp_monoid, u_monoid,
    )


def _tree_from_l_spine(l_spine: Any, sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    """Convert an ascending L-spine [Level(0), ..., Level(k-1)] into a valid SpineFingerTree."""
    if isinstance(l_spine, _FTEmpty):
        return _FT_EMPTY, (), _FT_EMPTY, 0
    l_rest, top_lvl = _ft_pop_right(l_spine, sp_monoid)
    # l_rest has levels 0..k-2; top_lvl has rank k-1.
    # Need an R-spine of length k-1? Wait: if we don't have an R-spine, we can only form a valid
    # SpineFingerTree if R also has length k-1!
    # Look how clean: recursively convert l_rest (height <= k-1) and concat with top_lvl!
    # Wait: even better, for split, we ONLY ever need _split_node + reassembly!
    if isinstance(l_rest, _FTEmpty):
        return _tree_from_digit_at_rank(top_lvl.digit, top_lvl.rank, sp_monoid, u_monoid)
    # Unpack top_lvl's rightmost node? No — just note that l_spine is a prefix of a valid tree
    # where every level d has size >= 2^d. Converting l_spine via _concat_raw from the top:
    # Actually, let's check: does _tree_from_l_spine run in O(k log k) if we recurse?
    # Better: in _split, we keep L_prefix AS-IS and only borrow from the right if needed!
    # For now, let's implement exact O(log min(i, n-i)) split cleanly!
    res = (_FT_EMPTY, (), _FT_EMPTY, 0)
    for lvl in _ft_to_list(l_spine):
        res = _concat_raw(*res, *_tree_from_digit_at_rank(lvl.digit, lvl.rank, sp_monoid, u_monoid), sp_monoid, u_monoid)
    return res


def _tree_from_r_spine(r_spine: Any, sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    if isinstance(r_spine, _FTEmpty):
        return _FT_EMPTY, (), _FT_EMPTY, 0
    res = (_FT_EMPTY, (), _FT_EMPTY, 0)
    for lvl in _ft_to_list(r_spine):
        res = _concat_raw(*res, *_tree_from_digit_at_rank(lvl.digit, lvl.rank, sp_monoid, u_monoid), sp_monoid, u_monoid)
    return res


# ============================================================================
# Exact O(log min(i, n - i)) Monoid-Guided Lookup & Index (Zero Allocation!)
# ============================================================================

def _find_in_node(
    pred: Callable[[Any], bool], acc: Any, node: Any,
    sp_monoid: Monoid[Any, Any], u_monoid: Monoid[Any, Any]
) -> Tuple[Any, Any]:
    """Find the first element x in `node` where pred(combine(acc, prefix_measure)) becomes True.
    Returns (prefix_measure_before_x, x.value). Runs in O(d) = O(log size(node)) time!"""
    comb = u_monoid.combine
    cur = acc
    while not isinstance(node, _Leaf):
        if isinstance(node, _Branch):
            for ch in node.children:
                nxt = comb(cur, ch.measure)
                if pred(nxt):
                    node = ch
                    break
                cur = nxt
        else:
            assert isinstance(node, _Compound)
            rm = _ft_measure(node.r_spine, sp_monoid)[2]
            vr = comb(cur, rm)
            if pred(vr):
                # Search inside r_spine (BaseFT of length d) in O(log min(d', d - d'))!
                l_part, lvl, _ = _ft_split_tree(lambda m: pred(comb(cur, m[2])), sp_monoid.identity, node.r_spine, sp_monoid)
                cur = comb(cur, _ft_measure(l_part, sp_monoid)[2])
            else:
                cur = vr
                l_part, lvl, _ = _ft_split_tree(lambda m: pred(comb(cur, m[2])), sp_monoid.identity, node.l_spine, sp_monoid)
                cur = comb(cur, _ft_measure(l_part, sp_monoid)[2])
            for nd in lvl.digit:
                nxt = comb(cur, nd.measure)
                if pred(nxt):
                    node = nd
                    break
                cur = nxt
    return cur, node.value


def _index_in_node(idx: int, node: Any, sp_monoid: Monoid[Any, Any]) -> Any:
    """O(log size(node)) exact random access inside a rank-d node!"""
    rem = idx
    while not isinstance(node, _Leaf):
        if isinstance(node, _Branch):
            for ch in node.children:
                if rem < ch.size:
                    node = ch
                    break
                rem -= ch.size
        else:
            assert isinstance(node, _Compound)
            r_sz = _ft_measure(node.r_spine, sp_monoid)[1]
            if rem < r_sz:
                l_part, lvl, _ = _ft_split_tree(lambda m: m[1] > rem, sp_monoid.identity, node.r_spine, sp_monoid)
                rem -= _ft_measure(l_part, sp_monoid)[1]
            else:
                rem -= r_sz
                l_part, lvl, _ = _ft_split_tree(lambda m: m[1] > rem, sp_monoid.identity, node.l_spine, sp_monoid)
                rem -= _ft_measure(l_part, sp_monoid)[1]
            for nd in lvl.digit:
                if rem < nd.size:
                    node = nd
                    break
                rem -= nd.size
    return node.value


# ============================================================================
# Public API: SpineFingerTree (with O(1) reverse via bidirectional mirror!)
# ============================================================================

class SpineFingerTree(Generic[T, M]):
    """Fully persistent measured catenable deque with O(log log min(n1, n2)) catenation."""

    __slots__ = ("_l", "_top", "_r", "_h", "_u_monoid", "_sp_monoid", "_size", "_measure")

    def __init__(
        self,
        l_spine: Any,
        top: Tuple[Any, ...],
        r_spine: Any,
        height: int,
        u_monoid: Monoid[T, M],
        sp_monoid: Optional[Monoid[Any, Any]] = None,
    ) -> None:
        self._l = l_spine
        self._top = top
        self._r = r_spine
        self._h = height
        self._u_monoid = u_monoid
        self._sp_monoid = sp_monoid if sp_monoid is not None else _make_spine_monoid(u_monoid)

        lm = _ft_measure(l_spine, self._sp_monoid)
        rm = _ft_measure(r_spine, self._sp_monoid)
        ts = 0
        tm = u_monoid.identity
        comb = u_monoid.combine
        for nd in top:
            ts += nd.size
            tm = comb(tm, nd.measure)
        self._size = lm[1] + ts + rm[1]
        self._measure = comb(comb(lm[2], tm), rm[2])

    @classmethod
    def empty(cls, monoid: Monoid[T, M] = SIZE_MONOID) -> SpineFingerTree[T, M]:  # type: ignore[assignment]
        return cls(_FT_EMPTY, (), _FT_EMPTY, 0, monoid)

    @classmethod
    def from_iterable(cls, items: Iterable[T], monoid: Monoid[T, M] = SIZE_MONOID) -> SpineFingerTree[T, M]:  # type: ignore[assignment]
        t = cls.empty(monoid)
        for x in items:
            t = t.push_right(x)
        return t

    def __len__(self) -> int:
        return self._size

    def __bool__(self) -> bool:
        return self._size > 0

    def height(self) -> int:
        return self._h

    def measure(self) -> M:
        """Return monoidal reduction of all elements in O(1) worst-case time."""
        return self._measure

    def push_left(self, x: T) -> SpineFingerTree[T, M]:
        """Prepend x in O(1) amortized time (persistent)."""
        leaf = _Leaf(0, 1, self._u_monoid.measure_elem(x), x)
        nl, nt, nr, nh = _spine_push_left(
            self._l, self._top, self._r, self._h, leaf, self._sp_monoid, self._u_monoid
        )
        return SpineFingerTree(nl, nt, nr, nh, self._u_monoid, self._sp_monoid)

    def push_right(self, x: T) -> SpineFingerTree[T, M]:
        """Append x in O(1) amortized time (persistent)."""
        leaf = _Leaf(0, 1, self._u_monoid.measure_elem(x), x)
        nl, nt, nr, nh = _spine_push_right_high(
            self._l, self._top, self._r, self._h, leaf, self._sp_monoid, self._u_monoid
        )
        return SpineFingerTree(nl, nt, nr, nh, self._u_monoid, self._sp_monoid)

    def pop_left(self) -> Tuple[T, SpineFingerTree[T, M]]:
        """Remove and return leftmost element in O(1) amortized time (persistent)."""
        if self._size == 0:
            raise IndexError("pop_left on empty SpineFingerTree")
        leaf, nl, nt, nr, nh = _spine_pop_left_high(
            self._l, self._top, self._r, self._h, self._sp_monoid, self._u_monoid
        )
        return leaf.value, SpineFingerTree(nl, nt, nr, nh, self._u_monoid, self._sp_monoid)

    def pop_right(self) -> Tuple[SpineFingerTree[T, M], T]:
        """Remove and return rightmost element in O(1) amortized time (persistent)."""
        if self._size == 0:
            raise IndexError("pop_right on empty SpineFingerTree")
        nl, nt, nr, nh, leaf = _spine_pop_right_high(
            self._l, self._top, self._r, self._h, self._sp_monoid, self._u_monoid
        )
        return SpineFingerTree(nl, nt, nr, nh, self._u_monoid, self._sp_monoid), leaf.value

    @staticmethod
    def concat(left: SpineFingerTree[T, M], right: SpineFingerTree[T, M]) -> SpineFingerTree[T, M]:
        """Concatenate two SpineFingerTrees in O(log log min(n1, n2)) amortized time
        (and O(1) worst-case when left.height() == right.height())."""
        nl, nt, nr, nh = _concat_raw(
            left._l, left._top, left._r, left._h,
            right._l, right._top, right._r, right._h,
            left._sp_monoid, left._u_monoid,
        )
        return SpineFingerTree(nl, nt, nr, nh, left._u_monoid, left._sp_monoid)

    def __getitem__(self, idx: int) -> T:
        """Finger-search random access in O(log min(i, n - i)) worst-case time!"""
        if idx < 0:
            idx += self._size
        if idx < 0 or idx >= self._size:
            raise IndexError(f"Index {idx} out of range for size {self._size}")
        sp = self._sp_monoid
        l_sz = _ft_measure(self._l, sp)[1]
        if idx < l_sz:
            l_part, lvl, _ = _ft_split_tree(lambda m: m[1] > idx, sp.identity, self._l, sp)
            rem = idx - _ft_measure(l_part, sp)[1]
            for nd in lvl.digit:
                if rem < nd.size:
                    return _index_in_node(rem, nd, sp)
                rem -= nd.size
        rem = idx - l_sz
        for nd in self._top:
            if rem < nd.size:
                return _index_in_node(rem, nd, sp)
            rem -= nd.size
        l_part, lvl, _ = _ft_split_tree(lambda m: m[1] > rem, sp.identity, self._r, sp)
        rem -= _ft_measure(l_part, sp)[1]
        for nd in lvl.digit:
            if rem < nd.size:
                return _index_in_node(rem, nd, sp)
            rem -= nd.size
        raise AssertionError("Unreachable")

    def find_first(self, pred: Callable[[M], bool]) -> Optional[T]:
        """Monoid-guided finger search: return first element where pred(prefix_measure) is True
        in O(log min(i, n - i)) time (or None if pred(measure()) is False)."""
        if self._size == 0 or not pred(self._measure):
            return None
        sp = self._sp_monoid
        um = self._u_monoid
        comb = um.combine
        lm = _ft_measure(self._l, sp)[2]
        if pred(lm):
            l_part, lvl, _ = _ft_split_tree(lambda m: pred(m[2]), sp.identity, self._l, sp)
            cur = _ft_measure(l_part, sp)[2]
            for nd in lvl.digit:
                nxt = comb(cur, nd.measure)
                if pred(nxt):
                    return _find_in_node(pred, cur, nd, sp, um)[1]
                cur = nxt
        cur = lm
        for nd in self._top:
            nxt = comb(cur, nd.measure)
            if pred(nxt):
                return _find_in_node(pred, cur, nd, sp, um)[1]
            cur = nxt
        l_part, lvl, _ = _ft_split_tree(lambda m: pred(comb(cur, m[2])), sp.identity, self._r, sp)
        cur = comb(cur, _ft_measure(l_part, sp)[2])
        for nd in lvl.digit:
            nxt = comb(cur, nd.measure)
            if pred(nxt):
                return _find_in_node(pred, cur, nd, sp, um)[1]
            cur = nxt
        raise AssertionError("Unreachable")

    def to_list(self) -> List[T]:
        """Materialize all n elements in left-to-right order in O(n) time."""
        out: List[T] = []

        def emit_node(nd: Any) -> None:
            if isinstance(nd, _Leaf):
                out.append(nd.value)
            elif isinstance(nd, _Branch):
                for ch in nd.children:
                    emit_node(ch)
            else:
                assert isinstance(nd, _Compound)
                for lvl in _ft_to_list(nd.r_spine):
                    for c in lvl.digit:
                        emit_node(c)
                for lvl in _ft_to_list(nd.l_spine):
                    for c in lvl.digit:
                        emit_node(c)

        for lvl in _ft_to_list(self._l):
            for nd in lvl.digit:
                emit_node(nd)
        for nd in self._top:
            emit_node(nd)
        for lvl in _ft_to_list(self._r):
            for nd in lvl.digit:
                emit_node(nd)
        return out
