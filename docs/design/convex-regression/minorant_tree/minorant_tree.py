"""
MinorantTree: Fully Persistent Dynamic Isotonic Regression Tree.

Maintains the exact weighted L2 (and universal Bregman-divergence) isotonic
regression of a dynamic ordered collection of weighted observations (k_i, w_i, y_i)
with w_i > 0, supporting:

  - O(n) worst-case build time and O(n) space
  - O(log^2 n) worst-case persistent insert, delete, and point update
  - O(log^2 n) worst-case persistent split, concatenate, and exact subrange fit
  - O(1) worst-case global positive-affine transform (y <- a*y + b, w <- c*w; a,c > 0)
  - O(log^2 n) worst-case range positive-affine transform on [k_L, k_R]
  - O(1) worst-case exact SSE, PAVA block count, min/max fitted values, and snapshots
  - O(log n) worst-case fitted value at rank/key, block bounds, threshold query,
    and weighted range sum of fitted values
  - O(m) output-sensitive materialization of all m PAVA blocks

Works with both standard floating-point numbers (float) and exact rational
arithmetic (fractions.Fraction).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Generic, Iterable, List, Optional, Sequence, Tuple, TypeVar

K = TypeVar("K")


# ============================================================================
# Inner Layer: Persistent Relative-Vector Hull Chain (AVL Tree of Hull Edges)
# ============================================================================

@dataclass(frozen=True, slots=True)
class ChainNode:
    """Immutable node in a persistent AVL tree of lower convex hull edges.

    Each node represents one PAVA block (one edge of the Greatest Convex Minorant)
    with positive weight `dw`, weighted sum `dy`, and item count `cnt`.
    Subtree aggregates are stored in translation-invariant relative coordinates,
    already incorporating the lazy positive-affine tag (tag_a, tag_b, tag_c).
    """
    dw: Any
    dy: Any
    cnt: int
    left: Optional[ChainNode]
    right: Optional[ChainNode]
    height: int
    sum_w: Any
    sum_y: Any
    sum_c: int
    sum_blocks: int
    sum_energy: Any
    min_slope: Any
    max_slope: Any
    tag_a: Any = 1
    tag_b: Any = 0
    tag_c: Any = 1


def _make_chain(
    dw: Any,
    dy: Any,
    cnt: int,
    left: Optional[ChainNode] = None,
    right: Optional[ChainNode] = None,
) -> ChainNode:
    slope = dy / dw
    energy = (dy * dy) / dw

    if left is not None:
        lh = left.height
        lw, ly, lc, lb, le = left.sum_w, left.sum_y, left.sum_c, left.sum_blocks, left.sum_energy
        min_s = left.min_slope
    else:
        lh = 0
        lw = ly = lc = lb = le = 0
        min_s = slope

    if right is not None:
        rh = right.height
        rw, ry, rc, rb, re = right.sum_w, right.sum_y, right.sum_c, right.sum_blocks, right.sum_energy
        max_s = right.max_slope
    else:
        rh = 0
        rw = ry = rc = rb = re = 0
        max_s = slope

    return ChainNode(
        dw=dw,
        dy=dy,
        cnt=cnt,
        left=left,
        right=right,
        height=(lh if lh > rh else rh) + 1,
        sum_w=lw + dw + rw,
        sum_y=ly + dy + ry,
        sum_c=lc + cnt + rc,
        sum_blocks=lb + 1 + rb,
        sum_energy=le + energy + re,
        min_slope=min_s,
        max_slope=max_s,
        tag_a=1,
        tag_b=0,
        tag_c=1,
    )


def _apply_chain_tag(node: Optional[ChainNode], a: Any, b: Any, c: Any) -> Optional[ChainNode]:
    if node is None or (a == 1 and b == 0 and c == 1):
        return node
    new_dw = c * node.dw
    new_dy = c * (a * node.dy + b * node.dw)
    new_sw = c * node.sum_w
    new_sy = c * (a * node.sum_y + b * node.sum_w)
    new_se = c * (a * a * node.sum_energy + 2 * a * b * node.sum_y + b * b * node.sum_w)
    return ChainNode(
        dw=new_dw,
        dy=new_dy,
        cnt=node.cnt,
        left=node.left,
        right=node.right,
        height=node.height,
        sum_w=new_sw,
        sum_y=new_sy,
        sum_c=node.sum_c,
        sum_blocks=node.sum_blocks,
        sum_energy=new_se,
        min_slope=a * node.min_slope + b,
        max_slope=a * node.max_slope + b,
        tag_a=a * node.tag_a,
        tag_b=a * node.tag_b + b,
        tag_c=c * node.tag_c,
    )


def _push_chain(node: ChainNode) -> Tuple[Optional[ChainNode], Optional[ChainNode]]:
    a, b, c = node.tag_a, node.tag_b, node.tag_c
    if a == 1 and b == 0 and c == 1:
        return node.left, node.right
    return _apply_chain_tag(node.left, a, b, c), _apply_chain_tag(node.right, a, b, c)


def _ch_h(node: Optional[ChainNode]) -> int:
    return node.height if node is not None else 0


def _chain_balance(
    dw: Any, dy: Any, cnt: int, left: Optional[ChainNode], right: Optional[ChainNode]
) -> ChainNode:
    lh = _ch_h(left)
    rh = _ch_h(right)
    if lh > rh + 1:
        assert left is not None
        ll, lr = _push_chain(left)
        if _ch_h(ll) >= _ch_h(lr):
            return _make_chain(left.dw, left.dy, left.cnt, ll, _make_chain(dw, dy, cnt, lr, right))
        assert lr is not None
        lrl, lrr = _push_chain(lr)
        return _make_chain(
            lr.dw,
            lr.dy,
            lr.cnt,
            _make_chain(left.dw, left.dy, left.cnt, ll, lrl),
            _make_chain(dw, dy, cnt, lrr, right),
        )
    if rh > lh + 1:
        assert right is not None
        rl, rr = _push_chain(right)
        if _ch_h(rr) >= _ch_h(rl):
            return _make_chain(right.dw, right.dy, right.cnt, _make_chain(dw, dy, cnt, left, rl), rr)
        assert rl is not None
        rll, rlr = _push_chain(rl)
        return _make_chain(
            rl.dw,
            rl.dy,
            rl.cnt,
            _make_chain(dw, dy, cnt, left, rll),
            _make_chain(right.dw, right.dy, right.cnt, rlr, rr),
        )
    return _make_chain(dw, dy, cnt, left, right)


def _chain_join(
    left: Optional[ChainNode], dw: Any, dy: Any, cnt: int, right: Optional[ChainNode]
) -> ChainNode:
    lh = _ch_h(left)
    rh = _ch_h(right)
    if lh > rh + 1:
        assert left is not None
        ll, lr = _push_chain(left)
        return _chain_balance(left.dw, left.dy, left.cnt, ll, _chain_join(lr, dw, dy, cnt, right))
    if rh > lh + 1:
        assert right is not None
        rl, rr = _push_chain(right)
        return _chain_balance(right.dw, right.dy, right.cnt, _chain_join(left, dw, dy, cnt, rl), rr)
    return _make_chain(dw, dy, cnt, left, right)


def _chain_pop_max(node: ChainNode) -> Tuple[Optional[ChainNode], Any, Any, int]:
    l, r = _push_chain(node)
    if r is None:
        return l, node.dw, node.dy, node.cnt
    nr, dw, dy, cnt = _chain_pop_max(r)
    return _chain_balance(node.dw, node.dy, node.cnt, l, nr), dw, dy, cnt


def _chain_pop_min(node: ChainNode) -> Tuple[Any, Any, int, Optional[ChainNode]]:
    l, r = _push_chain(node)
    if l is None:
        return node.dw, node.dy, node.cnt, r
    dw, dy, cnt, nl = _chain_pop_min(l)
    return dw, dy, cnt, _chain_balance(node.dw, node.dy, node.cnt, nl, r)


def _chain_concat(left: Optional[ChainNode], right: Optional[ChainNode]) -> Optional[ChainNode]:
    if left is None:
        return right
    if right is None:
        return left
    rest, dw, dy, cnt = _chain_pop_max(left)
    return _chain_join(rest, dw, dy, cnt, right)


def _chain_split_blocks(
    node: Optional[ChainNode], k: int
) -> Tuple[Optional[ChainNode], Optional[ChainNode]]:
    """Split chain into first k edges and remaining edges (0 <= k <= sum_blocks)."""
    if node is None or k <= 0:
        return None, node
    if k >= node.sum_blocks:
        return node, None
    l, r = _push_chain(node)
    lb = l.sum_blocks if l is not None else 0
    if k <= lb:
        ll, lr = _chain_split_blocks(l, k)
        return ll, _chain_join(lr, node.dw, node.dy, node.cnt, r)
    if k == lb + 1:
        return _chain_join(l, node.dw, node.dy, node.cnt, None), r
    rl, rr = _chain_split_blocks(r, k - lb - 1)
    return _chain_join(l, node.dw, node.dy, node.cnt, rl), rr


def _find_bridge(c_left: ChainNode, c_right: ChainNode) -> Tuple[int, int]:
    """Simultaneous O(log n) binary search for the strict lower common tangent.

    Precondition: c_left.max_slope > c_right.min_slope.
    Returns (left_keep, right_drop) with 0 <= left_keep < c_left.sum_blocks and
    1 <= right_drop <= c_right.sum_blocks, where:
      - edges 0..left_keep-1 of c_left survive,
      - edges 0..right_drop-1 of c_right are absorbed into the bridge.
    """
    u: Optional[ChainNode] = c_left
    v: Optional[ChainNode] = c_right

    w_split = c_left.sum_w
    l_pref_w: Any = 0
    l_pref_y: Any = 0
    l_pref_blocks = 0
    l_bound_slope: Any = None  # -infinity

    r_pref_w: Any = c_left.sum_w
    r_pref_y: Any = c_left.sum_y
    r_pref_blocks = 0
    r_bound_slope: Any = None  # +infinity

    while True:
        assert u is not None and v is not None
        u_left, u_right = _push_chain(u)
        v_left, v_right = _push_chain(v)

        if u_left is not None:
            pw = l_pref_w + u_left.sum_w
            py = l_pref_y + u_left.sum_y
            s_l_minus = u_left.max_slope
            u_lb = u_left.sum_blocks
        else:
            pw = l_pref_w
            py = l_pref_y
            s_l_minus = l_bound_slope
            u_lb = 0
        s_l_plus = u.dy / u.dw

        if v_left is not None:
            qw = r_pref_w + v_left.sum_w + v.dw
            qy = r_pref_y + v_left.sum_y + v.dy
            v_lb = v_left.sum_blocks
        else:
            qw = r_pref_w + v.dw
            qy = r_pref_y + v.dy
            v_lb = 0
        s_r_minus = v.dy / v.dw
        s_r_plus = v_right.min_slope if v_right is not None else r_bound_slope

        sigma = (qy - py) / (qw - pw)

        p_left_bad = (s_l_minus is not None) and (s_l_minus >= sigma)
        p_right_bad = sigma >= s_l_plus
        q_right_bad = (s_r_plus is not None) and (sigma >= s_r_plus)
        q_left_bad = s_r_minus >= sigma

        if not p_left_bad and not p_right_bad and not q_left_bad and not q_right_bad:
            return l_pref_blocks + u_lb, r_pref_blocks + v_lb + 1

        if p_left_bad and u_left is not None:
            u = u_left
        elif q_right_bad and v_right is not None:
            r_pref_w = qw
            r_pref_y = qy
            r_pref_blocks += v_lb + 1
            v = v_right
        elif p_right_bad and not q_left_bad and u_right is not None:
            l_pref_w = pw + u.dw
            l_pref_y = py + u.dy
            l_pref_blocks += u_lb + 1
            l_bound_slope = s_l_plus
            u = u_right
        elif q_left_bad and not p_right_bad and v_left is not None:
            r_bound_slope = s_r_minus
            v = v_left
        elif p_right_bad and q_left_bad:
            # Compare supporting lines l_p(w_split) vs l_q(w_split)
            lp_at_split = py + s_l_plus * (w_split - pw)
            lq_at_split = qy - s_r_minus * (qw - w_split)
            if lp_at_split <= lq_at_split and u_right is not None:
                l_pref_w = pw + u.dw
                l_pref_y = py + u.dy
                l_pref_blocks += u_lb + 1
                l_bound_slope = s_l_plus
                u = u_right
            elif v_left is not None:
                r_bound_slope = s_r_minus
                v = v_left
            elif u_right is not None:
                l_pref_w = pw + u.dw
                l_pref_y = py + u.dy
                l_pref_blocks += u_lb + 1
                l_bound_slope = s_l_plus
                u = u_right
            else:
                return l_pref_blocks + u_lb, r_pref_blocks + v_lb + 1
        else:
            # Floating-point boundary safeguard (never reached in exact arithmetic)
            return l_pref_blocks + u_lb, r_pref_blocks + v_lb + 1


def _merge_chains(c_left: Optional[ChainNode], c_right: Optional[ChainNode]) -> Optional[ChainNode]:
    """Merge two adjacent lower convex hulls in O(log n) worst-case time."""
    if c_left is None:
        return c_right
    if c_right is None:
        return c_left

    if c_left.max_slope < c_right.min_slope:
        return _chain_concat(c_left, c_right)

    if c_left.max_slope == c_right.min_slope:
        l_rest, ldw, ldy, lc = _chain_pop_max(c_left)
        rdw, rdy, rc, r_rest = _chain_pop_min(c_right)
        return _chain_join(l_rest, ldw + rdw, ldy + rdy, lc + rc, r_rest)

    left_keep, right_drop = _find_bridge(c_left, c_right)
    l_pref, l_disc = _chain_split_blocks(c_left, left_keep)
    r_disc, r_suff = _chain_split_blocks(c_right, right_drop)
    assert l_disc is not None and r_disc is not None

    bw = l_disc.sum_w + r_disc.sum_w
    by = l_disc.sum_y + r_disc.sum_y
    bc = l_disc.sum_c + r_disc.sum_c

    # Absorb any collinear boundary edge if floating-point rounding left one
    if l_pref is not None and l_pref.max_slope >= by / bw:
        l_pref, ldw, ldy, lc = _chain_pop_max(l_pref)
        bw, by, bc = bw + ldw, by + ldy, bc + lc
    if r_suff is not None and by / bw >= r_suff.min_slope:
        rdw, rdy, rc, r_suff = _chain_pop_min(r_suff)
        bw, by, bc = bw + rdw, by + rdy, bc + rc

    return _chain_join(l_pref, bw, by, bc, r_suff)


# ============================================================================
# Outer Layer: Leaf-Oriented Persistent AVL Tree of Observations
# ============================================================================

@dataclass(frozen=True, slots=True)
class OuterNode(Generic[K]):
    """Immutable node in the outer leaf-oriented persistent AVL tree."""
    is_leaf: bool
    height: int
    size: int
    min_key: K
    max_key: K
    sum_w: Any
    sum_y: Any
    sum_wy2: Any
    chain: ChainNode
    # Leaf payload (valid when is_leaf is True)
    w: Any = 0
    y: Any = 0
    # Internal payload (valid when is_leaf is False)
    left: Optional[OuterNode[K]] = None
    right: Optional[OuterNode[K]] = None
    # Lazy positive-affine tag (a > 0, c > 0) for internal nodes
    tag_a: Any = 1
    tag_b: Any = 0
    tag_c: Any = 1


def _make_leaf(key: K, w: Any, y: Any) -> OuterNode[K]:
    if w <= 0:
        raise ValueError(f"Observation weight must be strictly positive, got {w!r}")
    wy = w * y
    wy2 = wy * y
    return OuterNode(
        is_leaf=True,
        height=1,
        size=1,
        min_key=key,
        max_key=key,
        sum_w=w,
        sum_y=wy,
        sum_wy2=wy2,
        chain=_make_chain(w, wy, 1),
        w=w,
        y=y,
    )


def _make_internal(left: OuterNode[K], right: OuterNode[K]) -> OuterNode[K]:
    lh, rh = left.height, right.height
    merged = _merge_chains(left.chain, right.chain)
    assert merged is not None
    return OuterNode(
        is_leaf=False,
        height=(lh if lh > rh else rh) + 1,
        size=left.size + right.size,
        min_key=left.min_key,
        max_key=right.max_key,
        sum_w=left.sum_w + right.sum_w,
        sum_y=left.sum_y + right.sum_y,
        sum_wy2=left.sum_wy2 + right.sum_wy2,
        chain=merged,
        left=left,
        right=right,
        tag_a=1,
        tag_b=0,
        tag_c=1,
    )


def _apply_outer_tag(node: Optional[OuterNode[K]], a: Any, b: Any, c: Any) -> Optional[OuterNode[K]]:
    if node is None or (a == 1 and b == 0 and c == 1):
        return node
    new_sw = c * node.sum_w
    new_sy = c * (a * node.sum_y + b * node.sum_w)
    new_swy2 = c * (a * a * node.sum_wy2 + 2 * a * b * node.sum_y + b * b * node.sum_w)
    new_chain = _apply_chain_tag(node.chain, a, b, c)
    assert new_chain is not None
    if node.is_leaf:
        return OuterNode(
            is_leaf=True,
            height=1,
            size=1,
            min_key=node.min_key,
            max_key=node.max_key,
            sum_w=new_sw,
            sum_y=new_sy,
            sum_wy2=new_swy2,
            chain=new_chain,
            w=c * node.w,
            y=a * node.y + b,
        )
    return OuterNode(
        is_leaf=False,
        height=node.height,
        size=node.size,
        min_key=node.min_key,
        max_key=node.max_key,
        sum_w=new_sw,
        sum_y=new_sy,
        sum_wy2=new_swy2,
        chain=new_chain,
        left=node.left,
        right=node.right,
        tag_a=a * node.tag_a,
        tag_b=a * node.tag_b + b,
        tag_c=c * node.tag_c,
    )


def _push_outer(node: OuterNode[K]) -> Tuple[OuterNode[K], OuterNode[K]]:
    assert not node.is_leaf and node.left is not None and node.right is not None
    a, b, c = node.tag_a, node.tag_b, node.tag_c
    if a == 1 and b == 0 and c == 1:
        return node.left, node.right
    nl = _apply_outer_tag(node.left, a, b, c)
    nr = _apply_outer_tag(node.right, a, b, c)
    assert nl is not None and nr is not None
    return nl, nr


def _outer_balance(left: OuterNode[K], right: OuterNode[K]) -> OuterNode[K]:
    lh, rh = left.height, right.height
    if lh > rh + 1:
        ll, lr = _push_outer(left)
        if ll.height >= lr.height:
            return _make_internal(ll, _make_internal(lr, right))
        lrl, lrr = _push_outer(lr)
        return _make_internal(_make_internal(ll, lrl), _make_internal(lrr, right))
    if rh > lh + 1:
        rl, rr = _push_outer(right)
        if rr.height >= rl.height:
            return _make_internal(_make_internal(left, rl), rr)
        rll, rlr = _push_outer(rl)
        return _make_internal(_make_internal(left, rll), _make_internal(rlr, rr))
    return _make_internal(left, right)


def _outer_join(left: Optional[OuterNode[K]], right: Optional[OuterNode[K]]) -> Optional[OuterNode[K]]:
    if left is None:
        return right
    if right is None:
        return left
    if left.height > right.height + 1:
        ll, lr = _push_outer(left)
        joined = _outer_join(lr, right)
        assert joined is not None
        return _outer_balance(ll, joined)
    if right.height > left.height + 1:
        rl, rr = _push_outer(right)
        joined = _outer_join(left, rl)
        assert joined is not None
        return _outer_balance(joined, rr)
    return _make_internal(left, right)


def _outer_split_key(
    node: Optional[OuterNode[K]], key: K
) -> Tuple[Optional[OuterNode[K]], Optional[OuterNode[K]]]:
    """Split into (keys < key, keys >= key)."""
    if node is None:
        return None, None
    if node.is_leaf:
        if node.min_key < key:
            return node, None
        return None, node
    l, r = _push_outer(node)
    if key <= l.max_key:
        ll, lr = _outer_split_key(l, key)
        return ll, _outer_join(lr, r)
    if key <= r.min_key:
        return l, r
    rl, rr = _outer_split_key(r, key)
    return _outer_join(l, rl), rr


def _outer_split_key_le(
    node: Optional[OuterNode[K]], key: K
) -> Tuple[Optional[OuterNode[K]], Optional[OuterNode[K]]]:
    """Split into (keys <= key, keys > key)."""
    if node is None:
        return None, None
    if node.is_leaf:
        if node.min_key <= key:
            return node, None
        return None, node
    l, r = _push_outer(node)
    if key < l.max_key:
        ll, lr = _outer_split_key_le(l, key)
        return ll, _outer_join(lr, r)
    if key < r.min_key:
        return l, r
    rl, rr = _outer_split_key_le(r, key)
    return _outer_join(l, rl), rr


def _outer_split_rank(
    node: Optional[OuterNode[K]], rank: int
) -> Tuple[Optional[OuterNode[K]], Optional[OuterNode[K]]]:
    """Split into (first `rank` observations, remaining observations)."""
    if node is None or rank <= 0:
        return None, node
    if rank >= node.size:
        return node, None
    l, r = _push_outer(node)
    if rank < l.size:
        ll, lr = _outer_split_rank(l, rank)
        return ll, _outer_join(lr, r)
    if rank == l.size:
        return l, r
    rl, rr = _outer_split_rank(r, rank - l.size)
    return _outer_join(l, rl), rr


def _outer_upsert(node: Optional[OuterNode[K]], key: K, w: Any, y: Any) -> OuterNode[K]:
    """Insert or replace observation at `key` in O(log^2 n) worst-case time."""
    if node is None:
        return _make_leaf(key, w, y)
    if node.is_leaf:
        if key == node.min_key:
            return _make_leaf(key, w, y)
        leaf = _make_leaf(key, w, y)
        if key < node.min_key:
            return _make_internal(leaf, node)
        return _make_internal(node, leaf)
    l, r = _push_outer(node)
    if key <= l.max_key:
        return _outer_balance(_outer_upsert(l, key, w, y), r)
    return _outer_balance(l, _outer_upsert(r, key, w, y))


def _outer_delete(node: Optional[OuterNode[K]], key: K) -> Tuple[Optional[OuterNode[K]], bool]:
    """Delete observation at `key` in O(log^2 n) worst-case time."""
    if node is None:
        return None, False
    if node.is_leaf:
        if node.min_key == key:
            return None, True
        return node, False
    l, r = _push_outer(node)
    if key <= l.max_key:
        nl, deleted = _outer_delete(l, key)
        if not deleted:
            return node, False
        return (r if nl is None else _outer_balance(nl, r)), True
    nr, deleted = _outer_delete(r, key)
    if not deleted:
        return node, False
    return (l if nr is None else _outer_balance(l, nr)), True


def _outer_build(items: Sequence[Tuple[K, Any, Any]], lo: int, hi: int) -> OuterNode[K]:
    if hi - lo == 1:
        k, w, y = items[lo]
        return _make_leaf(k, w, y)
    mid = (lo + hi) >> 1
    return _make_internal(_outer_build(items, lo, mid), _outer_build(items, mid, hi))


# ============================================================================
# Public Persistent Data Structure API: MinorantTree
# ============================================================================

@dataclass(frozen=True, slots=True)
class PavaBlock:
    """One constant block (pool) in the optimal isotonic regression."""
    start_rank: int
    end_rank: int  # exclusive
    weight: Any
    weighted_sum: Any
    value: Any


class MinorantTree(Generic[K]):
    """Fully persistent dynamic isotonic regression tree.

    Every mutating operation returns a new MinorantTree instance sharing
    untouched subtrees with previous versions; all existing instances remain
    permanently immutable.
    """

    __slots__ = ("_root",)

    def __init__(self, _root: Optional[OuterNode[K]] = None) -> None:
        self._root = _root

    @classmethod
    def empty(cls) -> MinorantTree[K]:
        return cls(None)

    @classmethod
    def from_sorted(cls, items: Sequence[Tuple[K, Any, Any]]) -> MinorantTree[K]:
        """Build from strictly key-sorted (key, weight, y) triples in O(n) time & space."""
        if not items:
            return cls(None)
        for i in range(1, len(items)):
            if not (items[i - 1][0] < items[i][0]):
                raise ValueError("Items must have strictly increasing keys")
        return cls(_outer_build(items, 0, len(items)))

    @classmethod
    def from_items(cls, items: Iterable[Tuple[K, Any, Any]]) -> MinorantTree[K]:
        """Build from arbitrary (key, weight, y) triples in O(n log n) time."""
        sorted_items = sorted(items, key=lambda t: t[0])
        return cls.from_sorted(sorted_items)

    def __len__(self) -> int:
        return self._root.size if self._root is not None else 0

    def __bool__(self) -> bool:
        return self._root is not None

    # ---- O(1) Global Queries -----------------------------------------------

    def block_count(self) -> int:
        """Return the exact number of PAVA blocks m in O(1) time."""
        return self._root.chain.sum_blocks if self._root is not None else 0

    def sse(self) -> Any:
        """Return exact optimal weighted SSE = sum w_i (x_i* - y_i)^2 in O(1) time."""
        if self._root is None:
            return 0
        val = self._root.sum_wy2 - self._root.chain.sum_energy
        return 0 if (isinstance(val, float) and val < 0 and val > -1e-12) else val

    def min_fitted(self) -> Any:
        """Return the minimum fitted value x_1* in O(1) time."""
        if self._root is None:
            raise ValueError("Empty MinorantTree")
        return self._root.chain.min_slope

    def max_fitted(self) -> Any:
        """Return the maximum fitted value x_n* in O(1) time."""
        if self._root is None:
            raise ValueError("Empty MinorantTree")
        return self._root.chain.max_slope

    def total_weight(self) -> Any:
        return self._root.sum_w if self._root is not None else 0

    # ---- O(log n) Point, Threshold, and Range Queries ----------------------

    def rank_of_key(self, key: K) -> Tuple[int, bool]:
        """Return (rank, found) where rank is the number of keys strictly < key. O(log n)."""
        node = self._root
        rank = 0
        while node is not None:
            if node.is_leaf:
                if key == node.min_key:
                    return rank, True
                return (rank if key < node.min_key else rank + 1), False
            assert node.left is not None and node.right is not None
            if key <= node.left.max_key:
                node = node.left
            else:
                rank += node.left.size
                node = node.right
        return rank, False

    def key_at_rank(self, rank: int) -> K:
        """Return the key at 0-based `rank` in O(log n) time."""
        if self._root is None or rank < 0 or rank >= self._root.size:
            raise IndexError(f"Rank {rank} out of bounds for size {len(self)}")
        node = self._root
        rem = rank
        while not node.is_leaf:
            assert node.left is not None and node.right is not None
            if rem < node.left.size:
                node = node.left
            else:
                rem -= node.left.size
                node = node.right
        return node.min_key

    def block_at_rank(self, rank: int) -> PavaBlock:
        """Return the PAVA block containing 0-based `rank` in O(log m) <= O(log n) time."""
        if self._root is None or rank < 0 or rank >= self._root.size:
            raise IndexError(f"Rank {rank} out of bounds for size {len(self)}")
        node: Optional[ChainNode] = self._root.chain
        start = 0
        while node is not None:
            l, r = _push_chain(node)
            lc = l.sum_c if l is not None else 0
            if rank < start + lc:
                node = l
            elif rank < start + lc + node.cnt:
                return PavaBlock(
                    start_rank=start + lc,
                    end_rank=start + lc + node.cnt,
                    weight=node.dw,
                    weighted_sum=node.dy,
                    value=node.dy / node.dw,
                )
            else:
                start += lc + node.cnt
                node = r
        raise AssertionError("Unreachable")

    def fitted_at_rank(self, rank: int) -> Any:
        """Return exact optimal fitted value x*[rank] in O(log m) <= O(log n) time."""
        return self.block_at_rank(rank).value

    def fitted_at_key(self, key: K) -> Any:
        """Return exact optimal fitted value at `key` (or right-continuous step prediction
        for unseen keys: clips to endpoints, returns left-neighbor block fit otherwise). O(log n)."""
        if self._root is None:
            raise ValueError("Empty MinorantTree")
        rank, found = self.rank_of_key(key)
        if found:
            return self.fitted_at_rank(rank)
        if rank == 0:
            return self.min_fitted()
        if rank >= self._root.size:
            return self.max_fitted()
        return self.fitted_at_rank(rank - 1)

    def threshold_rank(self, tau: Any) -> int:
        """Return smallest 0-based rank i with x*[i] >= tau (or n if all < tau). O(log m)."""
        if self._root is None:
            return 0
        root_ch = self._root.chain
        if root_ch.max_slope < tau:
            return self._root.size
        if root_ch.min_slope >= tau:
            return 0
        node: Optional[ChainNode] = root_ch
        pref_c = 0
        while node is not None:
            l, r = _push_chain(node)
            if l is not None and l.max_slope >= tau:
                node = l
            else:
                if l is not None:
                    pref_c += l.sum_c
                if node.dy / node.dw >= tau:
                    return pref_c
                pref_c += node.cnt
                node = r
        return pref_c

    def threshold_key(self, tau: Any) -> Optional[K]:
        """Return smallest key k with x*(k) >= tau (or None if all < tau). O(log n)."""
        r = self.threshold_rank(tau)
        if r >= len(self):
            return None
        return self.key_at_rank(r)

    def prefix_fitted_weighted_sum(self, count: int) -> Any:
        """Return exact sum_{i=0}^{count-1} w_i * x*_i in O(log n) time."""
        if self._root is None or count <= 0:
            return 0
        if count >= self._root.size:
            return self._root.chain.sum_y
        # Find the block containing index `count - 1`
        blk = self.block_at_rank(count - 1)
        # All full blocks strictly before blk have exact sum of w_i * x*_i == sum of dy
        # We sum dy over all blocks with end_rank <= blk.start_rank, plus partial weight in blk
        full_dy = self._chain_prefix_dy_before_rank(blk.start_rank)
        if count == blk.end_rank:
            return full_dy + blk.weighted_sum
        # Partial block: weight of items [blk.start_rank, count) in outer tree
        w_part = self._outer_prefix_weight(count) - self._outer_prefix_weight(blk.start_rank)
        return full_dy + w_part * blk.value

    def range_fitted_weighted_sum(self, start_rank: int, end_rank: int) -> Any:
        """Return exact sum_{i=start_rank}^{end_rank-1} w_i * x*_i in O(log n) time."""
        if start_rank >= end_rank:
            return 0
        return self.prefix_fitted_weighted_sum(end_rank) - self.prefix_fitted_weighted_sum(start_rank)

    def _chain_prefix_dy_before_rank(self, target_rank: int) -> Any:
        if self._root is None or target_rank <= 0:
            return 0
        node: Optional[ChainNode] = self._root.chain
        total: Any = 0
        rem = target_rank
        while node is not None and rem > 0:
            l, r = _push_chain(node)
            lc = l.sum_c if l is not None else 0
            if rem <= lc:
                node = l
            else:
                if l is not None:
                    total += l.sum_y
                rem -= lc
                if rem >= node.cnt:
                    total += node.dy
                    rem -= node.cnt
                    node = r
                else:
                    break
        return total

    def _outer_prefix_weight(self, count: int) -> Any:
        if self._root is None or count <= 0:
            return 0
        if count >= self._root.size:
            return self._root.sum_w
        node = self._root
        rem = count
        total: Any = 0
        while not node.is_leaf:
            l, r = _push_outer(node)
            if rem <= l.size:
                if rem == l.size:
                    return total + l.sum_w
                node = l
            else:
                total += l.sum_w
                rem -= l.size
                node = r
        return total + (node.sum_w if rem > 0 else 0)

    # ---- O(m) Output-Sensitive Block Materialization -----------------------

    def blocks(self) -> List[PavaBlock]:
        """Materialize all m PAVA blocks in left-to-right order in O(m) time."""
        out: List[PavaBlock] = []
        if self._root is None:
            return out
        rank = 0

        def dfs(node: Optional[ChainNode]) -> None:
            nonlocal rank
            if node is None:
                return
            l, r = _push_chain(node)
            dfs(l)
            out.append(PavaBlock(rank, rank + node.cnt, node.dw, node.dy, node.dy / node.dw))
            rank += node.cnt
            dfs(r)

        dfs(self._root.chain)
        return out

    def fitted_values(self) -> List[Any]:
        """Materialize all n fitted values x*_0, ..., x*_{n-1} in O(n) time."""
        out: List[Any] = []
        for blk in self.blocks():
            out.extend([blk.value] * (blk.end_rank - blk.start_rank))
        return out

    # ---- O(1) Global & O(log^2 n) Dynamic / Persistent Updates -------------

    def upsert(self, key: K, weight: Any, y: Any) -> MinorantTree[K]:
        """Insert or update observation at `key`. O(log^2 n) worst-case, persistent."""
        return MinorantTree(_outer_upsert(self._root, key, weight, y))

    def delete(self, key: K) -> MinorantTree[K]:
        """Delete observation at `key` (no-op if absent). O(log^2 n) worst-case, persistent."""
        new_root, deleted = _outer_delete(self._root, key)
        return MinorantTree(new_root) if deleted else self

    def transform_all(self, a: Any = 1, b: Any = 0, c: Any = 1) -> MinorantTree[K]:
        """Apply y_i <- a*y_i + b and w_i <- c*w_i (a > 0, c > 0) globally in O(1) time."""
        if a <= 0 or c <= 0:
            raise ValueError("Affine transform requires a > 0 and c > 0")
        return MinorantTree(_apply_outer_tag(self._root, a, b, c))

    def split_by_key(self, key: K) -> Tuple[MinorantTree[K], MinorantTree[K]]:
        """Split into (keys < key, keys >= key) in O(log^2 n) worst-case time."""
        l, r = _outer_split_key(self._root, key)
        return MinorantTree(l), MinorantTree(r)

    def split_by_rank(self, rank: int) -> Tuple[MinorantTree[K], MinorantTree[K]]:
        """Split into (first `rank` items, remaining items) in O(log^2 n) worst-case time."""
        l, r = _outer_split_rank(self._root, rank)
        return MinorantTree(l), MinorantTree(r)

    @staticmethod
    def concat(left: MinorantTree[K], right: MinorantTree[K]) -> MinorantTree[K]:
        """Concatenate two key-separated MinorantTrees in O(log^2 n) worst-case time."""
        if left._root is not None and right._root is not None:
            if not (left._root.max_key < right._root.min_key):
                raise ValueError("All keys in left must be strictly less than all keys in right")
        return MinorantTree(_outer_join(left._root, right._root))

    def subrange_model(self, key_lo: K, key_hi: K) -> MinorantTree[K]:
        """Return exact isotonic regression model over closed key interval [key_lo, key_hi]
        in O(log^2 n) worst-case time without mutating self."""
        _, ge_lo = _outer_split_key(self._root, key_lo)
        mid, _ = _outer_split_key_le(ge_lo, key_hi)
        return MinorantTree(mid)

    def subrange_model_by_rank(self, start_rank: int, end_rank: int) -> MinorantTree[K]:
        """Return exact isotonic regression model over rank slice [start_rank, end_rank)
        in O(log^2 n) worst-case time without mutating self."""
        _, suffix = _outer_split_rank(self._root, start_rank)
        mid, _ = _outer_split_rank(suffix, end_rank - start_rank)
        return MinorantTree(mid)

    def transform_range(
        self, key_lo: K, key_hi: K, a: Any = 1, b: Any = 0, c: Any = 1
    ) -> MinorantTree[K]:
        """Apply y_i <- a*y_i + b, w_i <- c*w_i (a > 0, c > 0) to all keys in [key_lo, key_hi]
        in O(log^2 n) worst-case time."""
        if a <= 0 or c <= 0:
            raise ValueError("Affine transform requires a > 0 and c > 0")
        left, ge_lo = _outer_split_key(self._root, key_lo)
        mid, right = _outer_split_key_le(ge_lo, key_hi)
        mid_t = _apply_outer_tag(mid, a, b, c)
        return MinorantTree(_outer_join(_outer_join(left, mid_t), right))


# ============================================================================
# Reference O(n) Pool Adjacent Violators Algorithm (PAVA) for Verification
# ============================================================================

def reference_pava(items: Sequence[Tuple[Any, Any, Any]]) -> Tuple[List[PavaBlock], Any]:
    """Classical O(n) PAVA on key-sorted (key, weight, y) triples.

    Returns (blocks, sse). Strictly merges equal-mean adjacent blocks so the
    output matches MinorantTree's canonical strictly-increasing-slope form.
    """
    stack: List[List[Any]] = []  # [start_rank, count, sum_w, sum_y]
    total_wy2: Any = 0
    for idx, (_k, w, y) in enumerate(items):
        wy = w * y
        total_wy2 += wy * y
        stack.append([idx, 1, w, wy])
        while len(stack) >= 2:
            b1 = stack[-2]
            b2 = stack[-1]
            if b1[3] / b1[2] >= b2[3] / b2[2]:
                b1[1] += b2[1]
                b1[2] += b2[2]
                b1[3] += b2[3]
                stack.pop()
            else:
                break
    blocks = [
        PavaBlock(b[0], b[0] + b[1], b[2], b[3], b[3] / b[2])
        for b in stack
    ]
    energy = sum((b.weighted_sum * b.weighted_sum) / b.weight for b in blocks)
    return blocks, total_wy2 - energy
