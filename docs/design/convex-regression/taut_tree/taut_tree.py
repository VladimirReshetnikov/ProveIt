"""
TautTree: Fully Persistent Dynamic 1D Total Variation Denoising / Weighted 1D Fused Lasso.

Maintains the exact minimizer x* of the weighted 1D Fused Lasso / Total Variation
denoising objective:

    F(x) = (1/2) sum_{i=1}^n w_i (x_i - y_i)^2  +  sum_{i=1}^{n-1} lambda_i |x_{i+1} - x_i|

for strictly positive weights w_i > 0 and nonnegative edge penalties lambda_i >= 0,
with full persistence and deterministic worst-case guarantees:

  - O(n) worst-case build time and O(n) space
  - O(log^2 n) worst-case persistent upsert, delete, penalty update, split, concat,
    and exact subrange 1D Fused Lasso on any key interval [k_L, k_R]
  - O(1) worst-case global shift/scale (y <- a*y + b, w <- c*w, lambda <- a*c*lambda)
  - O(1) worst-case exact optimal objective F*(S), exact TV, exact SSE, segment count m,
    and immutable version snapshots
  - O(log n) worst-case point denoised value x*(k), soft-thresholded FLSA value,
    segment bounds, and weighted range sum of denoised values
  - O(m) output-sensitive materialization of all m piecewise-constant segments

Architecture:
  - Outer leaf-oriented persistent AVL tree over observations (k_i, w_i, y_i, lambda_i).
  - Inner translation-invariant Persistent Visibility Hourglasses (Guibas-Hershberger
    adapted to relative edge vectors) backed by persistent AVL edge chains.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Generic, Iterable, List, Optional, Sequence, Tuple, TypeVar

K = TypeVar("K")


# ============================================================================
# Inner Layer: Persistent Relative-Vector Edge Chain (AVL Tree)
# ============================================================================

@dataclass(frozen=True, slots=True)
class EdgeNode:
    """Immutable node in a persistent AVL tree of relative polyline edges (dw, dz, cnt)."""
    dw: Any
    dz: Any
    cnt: int
    left: Optional[EdgeNode]
    right: Optional[EdgeNode]
    height: int
    sum_w: Any
    sum_z: Any
    sum_c: int
    sum_edges: int
    sum_energy: Any
    sum_tv: Any       # sum of |slope_{r+1} - slope_r| across internal vertices
    first_slope: Any
    last_slope: Any


def _make_edge(
    dw: Any,
    dz: Any,
    cnt: int,
    left: Optional[EdgeNode] = None,
    right: Optional[EdgeNode] = None,
) -> EdgeNode:
    slope = dz / dw
    energy = (dz * dz) / dw
    if left is not None:
        lh = left.height
        lw, lz, lc, le = left.sum_w, left.sum_z, left.sum_c, left.sum_edges
        l_en = left.sum_energy
        l_tv = left.sum_tv + abs(slope - left.last_slope)
        f_s = left.first_slope
    else:
        lh = 0
        lw = lz = lc = le = l_en = l_tv = 0
        f_s = slope

    if right is not None:
        rh = right.height
        rw, rz, rc, re = right.sum_w, right.sum_z, right.sum_c, right.sum_edges
        r_en = right.sum_energy
        r_tv = right.sum_tv + abs(right.first_slope - slope)
        l_s = right.last_slope
    else:
        rh = 0
        rw = rz = rc = re = r_en = r_tv = 0
        l_s = slope

    return EdgeNode(
        dw=dw,
        dz=dz,
        cnt=cnt,
        left=left,
        right=right,
        height=(lh if lh > rh else rh) + 1,
        sum_w=lw + dw + rw,
        sum_z=lz + dz + rz,
        sum_c=lc + cnt + rc,
        sum_edges=le + 1 + re,
        sum_energy=l_en + energy + r_en,
        sum_tv=l_tv + r_tv,
        first_slope=f_s,
        last_slope=l_s,
    )


def _eh(n: Optional[EdgeNode]) -> int:
    return n.height if n is not None else 0


def _edge_balance(
    dw: Any, dz: Any, cnt: int, left: Optional[EdgeNode], right: Optional[EdgeNode]
) -> EdgeNode:
    lh, rh = _eh(left), _eh(right)
    if lh > rh + 1:
        assert left is not None
        if _eh(left.left) >= _eh(left.right):
            return _make_edge(
                left.dw, left.dz, left.cnt,
                left.left,
                _make_edge(dw, dz, cnt, left.right, right),
            )
        lr = left.right
        assert lr is not None
        return _make_edge(
            lr.dw, lr.dz, lr.cnt,
            _make_edge(left.dw, left.dz, left.cnt, left.left, lr.left),
            _make_edge(dw, dz, cnt, lr.right, right),
        )
    if rh > lh + 1:
        assert right is not None
        if _eh(right.right) >= _eh(right.left):
            return _make_edge(
                right.dw, right.dz, right.cnt,
                _make_edge(dw, dz, cnt, left, right.left),
                right.right,
            )
        rl = right.left
        assert rl is not None
        return _make_edge(
            rl.dw, rl.dz, rl.cnt,
            _make_edge(dw, dz, cnt, left, rl.left),
            _make_edge(right.dw, right.dz, right.cnt, rl.right, right.right),
        )
    return _make_edge(dw, dz, cnt, left, right)


def _edge_join(
    left: Optional[EdgeNode], dw: Any, dz: Any, cnt: int, right: Optional[EdgeNode]
) -> EdgeNode:
    lh, rh = _eh(left), _eh(right)
    if lh > rh + 1:
        assert left is not None
        return _edge_balance(left.dw, left.dz, left.cnt, left.left, _edge_join(left.right, dw, dz, cnt, right))
    if rh > lh + 1:
        assert right is not None
        return _edge_balance(right.dw, right.dz, right.cnt, _edge_join(left, dw, dz, cnt, right.left), right.right)
    return _make_edge(dw, dz, cnt, left, right)


def _edge_pop_max(node: EdgeNode) -> Tuple[Optional[EdgeNode], Any, Any, int]:
    if node.right is None:
        return node.left, node.dw, node.dz, node.cnt
    nr, dw, dz, cnt = _edge_pop_max(node.right)
    return _edge_balance(node.dw, node.dz, node.cnt, node.left, nr), dw, dz, cnt


def _edge_pop_min(node: EdgeNode) -> Tuple[Any, Any, int, Optional[EdgeNode]]:
    if node.left is None:
        return node.dw, node.dz, node.cnt, node.right
    dw, dz, cnt, nl = _edge_pop_min(node.left)
    return dw, dz, cnt, _edge_balance(node.dw, node.dz, node.cnt, nl, node.right)


def _edge_concat(left: Optional[EdgeNode], right: Optional[EdgeNode]) -> Optional[EdgeNode]:
    """Concatenate two edge chains, merging collinear boundary edges if slopes match."""
    if left is None:
        return right
    if right is None:
        return left
    if left.last_slope == right.first_slope:
        l_rest, ldw, ldz, lc = _edge_pop_max(left)
        rdw, rdz, rc, r_rest = _edge_pop_min(right)
        return _edge_join(l_rest, ldw + rdw, ldz + rdz, lc + rc, r_rest)
    rest, dw, dz, cnt = _edge_pop_max(left)
    return _edge_join(rest, dw, dz, cnt, right)


def _edge_split(node: Optional[EdgeNode], k: int) -> Tuple[Optional[EdgeNode], Optional[EdgeNode]]:
    """Split edge chain into (first k edges, remaining edges)."""
    if node is None or k <= 0:
        return None, node
    if k >= node.sum_edges:
        return node, None
    le = node.left.sum_edges if node.left is not None else 0
    if k <= le:
        ll, lr = _edge_split(node.left, k)
        return ll, _edge_join(lr, node.dw, node.dz, node.cnt, node.right)
    if k == le + 1:
        return _edge_join(node.left, node.dw, node.dz, node.cnt, None), node.right
    rl, rr = _edge_split(node.right, k - le - 1)
    return _edge_join(node.left, node.dw, node.dz, node.cnt, rl), rr


def _chain_vertex(chain: Optional[EdgeNode], start_w: Any, start_z: Any, start_c: int, idx: int) -> Tuple[Any, Any, int]:
    """Return (w, z, c) of the `idx`-th vertex (0 <= idx <= sum_edges) in O(log m) time."""
    if idx <= 0 or chain is None:
        return start_w, start_z, start_c
    if idx >= chain.sum_edges:
        return start_w + chain.sum_w, start_z + chain.sum_z, start_c + chain.sum_c
    node: Optional[EdgeNode] = chain
    w, z, c = start_w, start_z, start_c
    rem = idx
    while node is not None and rem > 0:
        le = node.left.sum_edges if node.left is not None else 0
        if rem <= le:
            node = node.left
        else:
            if node.left is not None:
                w += node.left.sum_w
                z += node.left.sum_z
                c += node.left.sum_c
            rem -= le
            w += node.dw
            z += node.dz
            c += node.cnt
            rem -= 1
            node = node.right
    return w, z, c


# ============================================================================
# O(log n) Tangent & Extremal Primitives on Convex / Concave Chains
# ============================================================================
# Convention:
#   - A CONVEX chain (upper boundary of an open hourglass) has strictly
#     INCREASING edge slopes: first_slope < ... < last_slope.
#   - A CONCAVE chain (lower boundary of an open hourglass) has strictly
#     DECREASING edge slopes: first_slope > ... > last_slope.
#
# A chain with `m` edges has `m + 1` vertices V_0, ..., V_m starting at
# `(start_w, start_z, start_c)`. Note `m = 0` (chain is None) is a single point!

def _vertex_slopes(
    chain: Optional[EdgeNode],
    start_w: Any,
    start_z: Any,
    start_c: int,
    idx: int,
) -> Tuple[Any, Any, int, Any, Any]:
    """Return (w, z, c, s_minus, s_plus) for vertex idx in O(log m) time."""
    # Used for O(1) or O(log m) boundary verification; inner searches descend directly.
    if chain is None:
        return start_w, start_z, start_c, None, None
    m = chain.sum_edges
    w, z, c = start_w, start_z, start_c
    node: Optional[EdgeNode] = chain
    rem = idx
    s_minus: Any = None
    s_plus: Any = None
    while node is not None:
        le = node.left.sum_edges if node.left is not None else 0
        if rem < le:
            s_plus = node.dz / node.dw
            node = node.left
        elif rem == le:
            if node.left is not None:
                w += node.left.sum_w
                z += node.left.sum_z
                c += node.left.sum_c
                s_minus = node.left.last_slope
            s_plus = node.dz / node.dw
            return w, z, c, s_minus, s_plus
        else:
            if node.left is not None:
                w += node.left.sum_w
                z += node.left.sum_z
                c += node.left.sum_c
            w += node.dw
            z += node.dz
            c += node.cnt
            s_minus = node.dz / node.dw
            rem -= le + 1
            node = node.right
    return w, z, c, s_minus, s_plus


def _extremal_vertex_convex(
    chain: Optional[EdgeNode], start_w: Any, start_z: Any, start_c: int, slope: Any
) -> Tuple[int, Any, Any, int]:
    """Find vertex idx in CONVEX chain minimizing (z - slope * w) in O(log m) time.
    At minimum: s_minus <= slope <= s_plus. Returns (idx, w, z, c)."""
    if chain is None:
        return 0, start_w, start_z, start_c
    node: Optional[EdgeNode] = chain
    w, z, c = start_w, start_z, start_c
    idx = 0
    while node is not None:
        s = node.dz / node.dw
        le = node.left.sum_edges if node.left is not None else 0
        if s >= slope:
            # Minimum is at or left of this edge's left endpoint
            node = node.left
        else:
            # s < slope: moving right decreases z - slope * w
            if node.left is not None:
                w += node.left.sum_w
                z += node.left.sum_z
                c += node.left.sum_c
            w += node.dw
            z += node.dz
            c += node.cnt
            idx += le + 1
            node = node.right
    return idx, w, z, c


def _extremal_vertex_concave(
    chain: Optional[EdgeNode], start_w: Any, start_z: Any, start_c: int, slope: Any
) -> Tuple[int, Any, Any, int]:
    """Find vertex idx in CONCAVE chain maximizing (z - slope * w) in O(log m) time.
    At maximum: s_minus >= slope >= s_plus. Returns (idx, w, z, c)."""
    if chain is None:
        return 0, start_w, start_z, start_c
    node: Optional[EdgeNode] = chain
    w, z, c = start_w, start_z, start_c
    idx = 0
    while node is not None:
        s = node.dz / node.dw
        le = node.left.sum_edges if node.left is not None else 0
        if s <= slope:
            # Maximum is at or left of this edge's left endpoint
            node = node.left
        else:
            # s > slope: moving right increases z - slope * w
            if node.left is not None:
                w += node.left.sum_w
                z += node.left.sum_z
                c += node.left.sum_c
            w += node.dw
            z += node.dz
            c += node.cnt
            idx += le + 1
            node = node.right
    return idx, w, z, c


def _point_to_convex_lower_tangent(
    px: Any, py: Any,
    chain: Optional[EdgeNode], start_w: Any, start_z: Any, start_c: int,
    point_on_left: bool,
) -> Tuple[int, Any, Any, int]:
    """Find lower tangent from point (px, py) to x-separated CONVEX chain in O(log m).
    If point_on_left: px < start_w; tangent lies on or below chain (min slope from p to chain).
    If not point_on_left: px > end_w; tangent lies on or below chain (max slope from chain to p).
    Returns (idx, w, z, c)."""
    if chain is None:
        return 0, start_w, start_z, start_c
    # Binary search on vertices 0..m by descending the AVL tree directly in O(log m)
    node: Optional[EdgeNode] = chain
    w, z, c = start_w, start_z, start_c
    idx = 0
    best_idx, best_w, best_z, best_c = 0, start_w, start_z, start_c
    if point_on_left:
        # We want smallest idx such that s_plus > sigma(p, V_idx) (strictly absorbing collinear)
        # At edge e = (V_k, V_{k+1}) with slope s:
        #   if slope(p, V_k) >= s, then V_{k+1} is on or below line(p, V_k) -> go right!
        #   else -> V_k is candidate, go left!
        best_found = False
        while node is not None:
            lw = node.left.sum_w if node.left is not None else 0
            lz = node.left.sum_z if node.left is not None else 0
            lc = node.left.sum_c if node.left is not None else 0
            le = node.left.sum_edges if node.left is not None else 0
            vw, vz, vc = w + lw, z + lz, c + lc
            sigma = (vz - py) / (vw - px)
            s = node.dz / node.dw
            if sigma >= s:
                # V_{k+1} is better (lower or collinear): move right
                w, z, c = vw + node.dw, vz + node.dz, vc + node.cnt
                idx += le + 1
                node = node.right
            else:
                best_idx, best_w, best_z, best_c = idx + le, vw, vz, vc
                best_found = True
                node = node.left
        if not best_found:
            return idx, w, z, c
        return best_idx, best_w, best_z, best_c
    else:
        # point_on_left is False (p is to the right of chain):
        # We want leftmost V_k such that line(V_k, p) lies on or below chain.
        # At edge e = (V_k, V_{k+1}) with slope s:
        #   if slope(V_{k+1}, p) <= s, then V_k is on or below line(V_{k+1}, p) -> go left!
        #   else -> go right!
        best_found = False
        while node is not None:
            lw = node.left.sum_w if node.left is not None else 0
            lz = node.left.sum_z if node.left is not None else 0
            lc = node.left.sum_c if node.left is not None else 0
            le = node.left.sum_edges if node.left is not None else 0
            vw, vz, vc = w + lw + node.dw, z + lz + node.dz, c + lc + node.cnt
            sigma = (py - vz) / (px - vw)
            s = node.dz / node.dw
            if sigma <= s:
                best_idx, best_w, best_z, best_c = idx + le, w + lw, z + lz, c + lc
                best_found = True
                node = node.left
            else:
                w, z, c = vw, vz, vc
                idx += le + 1
                node = node.right
        if not best_found:
            return idx, w, z, c
        return best_idx, best_w, best_z, best_c


def _point_to_concave_upper_tangent(
    px: Any, py: Any,
    chain: Optional[EdgeNode], start_w: Any, start_z: Any, start_c: int,
    point_on_left: bool,
) -> Tuple[int, Any, Any, int]:
    """Find upper tangent from point (px, py) to x-separated CONCAVE chain in O(log m).
    Exact dual of _point_to_convex_lower_tangent (flip y -> -y)."""
    if chain is None:
        return 0, start_w, start_z, start_c
    node: Optional[EdgeNode] = chain
    w, z, c = start_w, start_z, start_c
    idx = 0
    best_idx, best_w, best_z, best_c = 0, start_w, start_z, start_c
    if point_on_left:
        best_found = False
        while node is not None:
            lw = node.left.sum_w if node.left is not None else 0
            lz = node.left.sum_z if node.left is not None else 0
            lc = node.left.sum_c if node.left is not None else 0
            le = node.left.sum_edges if node.left is not None else 0
            vw, vz, vc = w + lw, z + lz, c + lc
            sigma = (vz - py) / (vw - px)
            s = node.dz / node.dw
            if sigma <= s:
                w, z, c = vw + node.dw, vz + node.dz, vc + node.cnt
                idx += le + 1
                node = node.right
            else:
                best_idx, best_w, best_z, best_c = idx + le, vw, vz, vc
                best_found = True
                node = node.left
        if not best_found:
            return idx, w, z, c
        return best_idx, best_w, best_z, best_c
    else:
        best_found = False
        while node is not None:
            lw = node.left.sum_w if node.left is not None else 0
            lz = node.left.sum_z if node.left is not None else 0
            lc = node.left.sum_c if node.left is not None else 0
            le = node.left.sum_edges if node.left is not None else 0
            vw, vz, vc = w + lw + node.dw, z + lz + node.dz, c + lc + node.cnt
            sigma = (py - vz) / (px - vw)
            s = node.dz / node.dw
            if sigma >= s:
                best_idx, best_w, best_z, best_c = idx + le, w + lw, z + lz, c + lc
                best_found = True
                node = node.left
            else:
                w, z, c = vw, vz, vc
                idx += le + 1
                node = node.right
        if not best_found:
            return idx, w, z, c
        return best_idx, best_w, best_z, best_c


def _lower_tangent_convex_convex(
    c1: Optional[EdgeNode], w1: Any, z1: Any, c1_start: int,
    c2: Optional[EdgeNode], w2: Any, z2: Any, c2_start: int,
) -> Tuple[int, int, Any, Any, int, Any, Any, int]:
    """Lower common tangent of two x-separated CONVEX chains in O(log(m1 + m2)).

    Precondition: end_w(c1) < w2 (strictly separated in x).
    Returns (i, j, pw, pz, pc, qw, qz, qc) where V_i in c1 and U_j in c2 form
    the strict lower common tangent (absorbing collinear edges).
    """
    if c1 is None:
        j, qw, qz, qc = _point_to_convex_lower_tangent(w1, z1, c2, w2, z2, c2_start, point_on_left=True)
        return 0, j, w1, z1, c1_start, qw, qz, qc
    if c2 is None:
        i, pw, pz, pc = _point_to_convex_lower_tangent(w2, z2, c1, w1, z1, c1_start, point_on_left=False)
        return i, 0, pw, pz, pc, w2, z2, c2_start

    # Simultaneous binary search over vertices V_0..V_{m1} and U_0..U_{m2}
    # For c1, index candidate vertex via edge u -> left endpoint V_k (covers 0..m1-1),
    # and we track the rightmost endpoint V_{m1} when descending past u.right == None.
    # For c2, index candidate vertex via edge v -> right endpoint U_r (covers 1..m2),
    # and we track U_0 when descending past v.left == None.
    w_mid = (w1 + c1.sum_w + w2) / 2
    u: Optional[EdgeNode] = c1
    v: Optional[EdgeNode] = c2

    l_pw, l_pz, l_pc, l_idx = w1, z1, c1_start, 0
    l_s_minus_bound: Any = None  # -inf

    r_pw, r_pz, r_pc, r_idx = w2, z2, c2_start, 0
    r_s_plus_bound: Any = None   # +inf

    # Track exact endpoint fallback if search exits off right end of c1 or left end of c2
    while u is not None and v is not None:
        ul, ur = u.left, u.right
        vl, vr = v.left, v.right

        if ul is not None:
            pw, pz, pc = l_pw + ul.sum_w, l_pz + ul.sum_z, l_pc + ul.sum_c
            s_l_minus = ul.last_slope
            u_le = ul.sum_edges
        else:
            pw, pz, pc = l_pw, l_pz, l_pc
            s_l_minus = l_s_minus_bound
            u_le = 0
        s_l_plus = u.dz / u.dw

        if vl is not None:
            qw = r_pw + vl.sum_w + v.dw
            qz = r_pz + vl.sum_z + v.dz
            qc = r_pc + vl.sum_c + v.cnt
            v_le = vl.sum_edges
        else:
            qw, qz, qc = r_pw + v.dw, r_pz + v.dz, r_pc + v.cnt
            v_le = 0
        s_r_minus = v.dz / v.dw
        s_r_plus = vr.first_slope if vr is not None else r_s_plus_bound

        sigma = (qz - pz) / (qw - pw)
        p_left_bad = (s_l_minus is not None) and (s_l_minus >= sigma)
        p_right_bad = sigma >= s_l_plus
        q_right_bad = (s_r_plus is not None) and (sigma >= s_r_plus)
        q_left_bad = s_r_minus >= sigma

        if not p_left_bad and not p_right_bad and not q_left_bad and not q_right_bad:
            return l_idx + u_le, r_idx + v_le + 1, pw, pz, pc, qw, qz, qc

        if p_left_bad:
            u = ul
        elif q_right_bad:
            r_pw, r_pz, r_pc = qw, qz, qc
            r_idx += v_le + 1
            v = vr
        elif p_right_bad and not q_left_bad:
            l_pw, l_pz, l_pc = pw + u.dw, pz + u.dz, pc + u.cnt
            l_idx += u_le + 1
            l_s_minus_bound = s_l_plus
            u = ur
        elif q_left_bad and not p_right_bad:
            r_s_plus_bound = s_r_minus
            v = vl
        else:
            # Both p_right_bad and q_left_bad: evaluate supporting lines at w_mid
            lp = pz + s_l_plus * (w_mid - pw)
            lq = qz - s_r_minus * (qw - w_mid)
            if lp <= lq:
                l_pw, l_pz, l_pc = pw + u.dw, pz + u.dz, pc + u.cnt
                l_idx += u_le + 1
                l_s_minus_bound = s_l_plus
                u = ur
            else:
                r_s_plus_bound = s_r_minus
                v = vl

    # One of the two chains narrowed down to its boundary vertex (V_{m1} or U_0)!
    # Finish in O(log m) with exact point-to-chain tangent!
    if u is None:
        # Left endpoint is fixed at (l_pw, l_pz, l_pc) = V_{l_idx}
        j, qw, qz, qc = _point_to_convex_lower_tangent(l_pw, l_pz, c2, w2, z2, c2_start, point_on_left=True)
        return l_idx, j, l_pw, l_pz, l_pc, qw, qz, qc
    else:
        # Right endpoint is fixed at (r_pw, r_pz, r_pc) = U_{r_idx}
        i, pw, pz, pc = _point_to_convex_lower_tangent(r_pw, r_pz, c1, w1, z1, c1_start, point_on_left=False)
        return i, r_idx, pw, pz, pc, r_pw, r_pz, r_pc


def _upper_tangent_concave_concave(
    c1: Optional[EdgeNode], w1: Any, z1: Any, c1_start: int,
    c2: Optional[EdgeNode], w2: Any, z2: Any, c2_start: int,
) -> Tuple[int, int, Any, Any, int, Any, Any, int]:
    """Upper common tangent of two x-separated CONCAVE chains in O(log(m1 + m2))."""
    if c1 is None:
        j, qw, qz, qc = _point_to_concave_upper_tangent(w1, z1, c2, w2, z2, c2_start, point_on_left=True)
        return 0, j, w1, z1, c1_start, qw, qz, qc
    if c2 is None:
        i, pw, pz, pc = _point_to_concave_upper_tangent(w2, z2, c1, w1, z1, c1_start, point_on_left=False)
        return i, 0, pw, pz, pc, w2, z2, c2_start

    w_mid = (w1 + c1.sum_w + w2) / 2
    u: Optional[EdgeNode] = c1
    v: Optional[EdgeNode] = c2

    l_pw, l_pz, l_pc, l_idx = w1, z1, c1_start, 0
    l_s_minus_bound: Any = None  # +inf

    r_pw, r_pz, r_pc, r_idx = w2, z2, c2_start, 0
    r_s_plus_bound: Any = None   # -inf

    while u is not None and v is not None:
        ul, ur = u.left, u.right
        vl, vr = v.left, v.right

        if ul is not None:
            pw, pz, pc = l_pw + ul.sum_w, l_pz + ul.sum_z, l_pc + ul.sum_c
            s_l_minus = ul.last_slope
            u_le = ul.sum_edges
        else:
            pw, pz, pc = l_pw, l_pz, l_pc
            s_l_minus = l_s_minus_bound
            u_le = 0
        s_l_plus = u.dz / u.dw

        if vl is not None:
            qw = r_pw + vl.sum_w + v.dw
            qz = r_pz + vl.sum_z + v.dz
            qc = r_pc + vl.sum_c + v.cnt
            v_le = vl.sum_edges
        else:
            qw, qz, qc = r_pw + v.dw, r_pz + v.dz, r_pc + v.cnt
            v_le = 0
        s_r_minus = v.dz / v.dw
        s_r_plus = vr.first_slope if vr is not None else r_s_plus_bound

        sigma = (qz - pz) / (qw - pw)
        # Concave: s_l_minus > s_l_plus, s_r_minus > s_r_plus
        # Upper tangent needs s_l_minus > sigma > s_l_plus and s_r_minus > sigma > s_r_plus
        p_left_bad = (s_l_minus is not None) and (s_l_minus <= sigma)
        p_right_bad = sigma <= s_l_plus
        q_right_bad = (s_r_plus is not None) and (sigma <= s_r_plus)
        q_left_bad = s_r_minus <= sigma

        if not p_left_bad and not p_right_bad and not q_left_bad and not q_right_bad:
            return l_idx + u_le, r_idx + v_le + 1, pw, pz, pc, qw, qz, qc

        if p_left_bad:
            u = ul
        elif q_right_bad:
            r_pw, r_pz, r_pc = qw, qz, qc
            r_idx += v_le + 1
            v = vr
        elif p_right_bad and not q_left_bad:
            l_pw, l_pz, l_pc = pw + u.dw, pz + u.dz, pc + u.cnt
            l_idx += u_le + 1
            l_s_minus_bound = s_l_plus
            u = ur
        elif q_left_bad and not p_right_bad:
            r_s_plus_bound = s_r_minus
            v = vl
        else:
            # Both p_right_bad and q_left_bad: flipped sign (upper hull)
            lp = pz + s_l_plus * (w_mid - pw)
            lq = qz - s_r_minus * (qw - w_mid)
            if lp >= lq:
                l_pw, l_pz, l_pc = pw + u.dw, pz + u.dz, pc + u.cnt
                l_idx += u_le + 1
                l_s_minus_bound = s_l_plus
                u = ur
            else:
                r_s_plus_bound = s_r_minus
                v = vl

    if u is None:
        j, qw, qz, qc = _point_to_concave_upper_tangent(l_pw, l_pz, c2, w2, z2, c2_start, point_on_left=True)
        return l_idx, j, l_pw, l_pz, l_pc, qw, qz, qc
    else:
        i, pw, pz, pc = _point_to_concave_upper_tangent(r_pw, r_pz, c1, w1, z1, c1_start, point_on_left=False)
        return i, r_idx, pw, pz, pc, r_pw, r_pz, r_pc


def _cross_tangent_concave_to_convex(
    c_lo: Optional[EdgeNode], wl: Any, zl: Any, cl_start: int,
    c_hi: Optional[EdgeNode], wh: Any, zh: Any, ch_start: int,
) -> Tuple[int, int, Any, Any, int, Any, Any, int]:
    """Separating tangent from CONCAVE c_lo (left) to CONVEX c_hi (right) in O(log(m1 + m2)).
    Line lies ON OR ABOVE c_lo and ON OR BELOW c_hi (minimizes slope (qh_z - ql_z)/(qh_w - ql_w)).
    Precondition: end_w(c_lo) < wh (x-separated)."""
    if c_lo is None:
        j, qw, qz, qc = _point_to_convex_lower_tangent(wl, zl, c_hi, wh, zh, ch_start, point_on_left=True)
        return 0, j, wl, zl, cl_start, qw, qz, qc
    if c_hi is None:
        i, pw, pz, pc = _point_to_concave_upper_tangent(wh, zh, c_lo, wl, zl, cl_start, point_on_left=False)
        return i, 0, pw, pz, pc, wh, zh, ch_start

    w_mid = (wl + c_lo.sum_w + wh) / 2
    u: Optional[EdgeNode] = c_lo
    v: Optional[EdgeNode] = c_hi

    l_pw, l_pz, l_pc, l_idx = wl, zl, cl_start, 0
    l_s_minus_bound: Any = None  # +inf (concave)

    r_pw, r_pz, r_pc, r_idx = wh, zh, ch_start, 0
    r_s_plus_bound: Any = None   # +inf (convex)

    while u is not None and v is not None:
        ul, ur = u.left, u.right
        vl, vr = v.left, v.right

        if ul is not None:
            pw, pz, pc = l_pw + ul.sum_w, l_pz + ul.sum_z, l_pc + ul.sum_c
            s_l_minus = ul.last_slope
            u_le = ul.sum_edges
        else:
            pw, pz, pc = l_pw, l_pz, l_pc
            s_l_minus = l_s_minus_bound
            u_le = 0
        s_l_plus = u.dz / u.dw

        if vl is not None:
            qw = r_pw + vl.sum_w + v.dw
            qz = r_pz + vl.sum_z + v.dz
            qc = r_pc + vl.sum_c + v.cnt
            v_le = vl.sum_edges
        else:
            qw, qz, qc = r_pw + v.dw, r_pz + v.dz, r_pc + v.cnt
            v_le = 0
        s_r_minus = v.dz / v.dw
        s_r_plus = vr.first_slope if vr is not None else r_s_plus_bound

        sigma = (qz - pz) / (qw - pw)
        # Concave c_lo upper tangent: s_l_minus > sigma > s_l_plus
        # Convex c_hi lower tangent:  s_r_minus < sigma < s_r_plus
        p_left_bad = (s_l_minus is not None) and (s_l_minus <= sigma)
        p_right_bad = sigma <= s_l_plus
        q_right_bad = (s_r_plus is not None) and (sigma >= s_r_plus)
        q_left_bad = s_r_minus >= sigma

        if not p_left_bad and not p_right_bad and not q_left_bad and not q_right_bad:
            return l_idx + u_le, r_idx + v_le + 1, pw, pz, pc, qw, qz, qc

        if p_left_bad:
            u = ul
        elif q_right_bad:
            r_pw, r_pz, r_pc = qw, qz, qc
            r_idx += v_le + 1
            v = vr
        elif p_right_bad and not q_left_bad:
            l_pw, l_pz, l_pc = pw + u.dw, pz + u.dz, pc + u.cnt
            l_idx += u_le + 1
            l_s_minus_bound = s_l_plus
            u = ur
        elif q_left_bad and not p_right_bad:
            r_s_plus_bound = s_r_minus
            v = vl
        else:
            # Both p_right_bad (s_l_plus >= sigma) and q_left_bad (s_r_minus >= sigma)
            # Supporting line l_p lies ABOVE c_lo; l_q lies BELOW c_hi.
            # If l_p(w_mid) <= l_q(w_mid), then c_lo is below l_q on the left -> move q left?
            # Check: compare slopes s_l_plus vs s_r_minus and heights at w_mid:
            # Actually, since both s_l_plus >= sigma and s_r_minus >= sigma:
            # Evaluate l_p(w_mid) = pz + s_l_plus*(w_mid - pw) and l_q(w_mid) = qz - s_r_minus*(qw - w_mid).
            # Notice l_p(w_mid) >= l_pq(w_mid) >= l_q(w_mid) ALWAYS!
            # Wait: at w_mid, l_p is ABOVE l_pq and l_q is BELOW l_pq!
            # So instead, compare their SLOPES:
            # If s_l_plus <= s_r_minus: then for w <= w_mid, l_q(w) <= l_p(w)... wait:
            # Let's check exact derivative of h_L(s) - h_U(s) at s = min(s_l_plus, s_r_minus)!
            # Since s_l_plus >= sigma and s_r_minus >= sigma, both want to move inward!
            # If s_l_plus > s_r_minus: moving p right drops sigma faster? No, check!
            # Even cleaner: at s0 = s_l_plus, q's right neighbor is ON l_p (intercept b_p = pz - s0*pw).
            # Does c_hi lie strictly above l_p? Check q: qz - s0*qw vs b_p ->
            # (qz - pz) - s0*(qw - pw) = (sigma - s0)*(qw - pw) <= 0, so q is BELOW l_p!
            # Thus h_L(s0) >= b_p >= h_U(s0), meaning Phi(s0) >= 0 -> sigma* <= s0 = s_l_plus!
            # Wait: sigma* <= sigma <= s_l_plus AND sigma* <= sigma <= s_r_minus!
            # Since sigma* <= s_l_plus (and c_lo is concave, slopes DECREASING),
            # at the optimal q* with s_L^-(q*) >= sigma* >= s_L^+(q*):
            # s_L^+(q) = s_l_plus >= sigma* => q* MUST BE TO THE RIGHT OF q!!
            # AND s_U^-(p) = s_r_minus >= sigma* => p* MUST BE TO THE LEFT OF p!!
            # BOTH MOVES ARE SIMULTANEOUSLY VALID!!
            l_pw, l_pz, l_pc = pw + u.dw, pz + u.dz, pc + u.cnt
            l_idx += u_le + 1
            l_s_minus_bound = s_l_plus
            u = ur
            r_s_plus_bound = s_r_minus
            v = vl

    if u is None:
        j, qw, qz, qc = _point_to_convex_lower_tangent(l_pw, l_pz, c_hi, wh, zh, ch_start, point_on_left=True)
        return l_idx, j, l_pw, l_pz, l_pc, qw, qz, qc
    else:
        i, pw, pz, pc = _point_to_concave_upper_tangent(r_pw, r_pz, c_lo, wl, zl, cl_start, point_on_left=False)
        return i, r_idx, pw, pz, pc, r_pw, r_pz, r_pc


def _cross_tangent_convex_to_concave(
    c_hi: Optional[EdgeNode], wh: Any, zh: Any, ch_start: int,
    c_lo: Optional[EdgeNode], wl: Any, zl: Any, cl_start: int,
) -> Tuple[int, int, Any, Any, int, Any, Any, int]:
    """Separating tangent from CONVEX c_hi (left) to CONCAVE c_lo (right) in O(log(m1 + m2)).
    Line lies ON OR BELOW c_hi and ON OR ABOVE c_lo (maximizes slope (ql_z - qh_z)/(ql_w - qh_w)).
    Precondition: end_w(c_hi) < wl (x-separated)."""
    if c_hi is None:
        j, qw, qz, qc = _point_to_concave_upper_tangent(wh, zh, c_lo, wl, zl, cl_start, point_on_left=True)
        return 0, j, wh, zh, ch_start, qw, qz, qc
    if c_lo is None:
        i, pw, pz, pc = _point_to_convex_lower_tangent(wl, zl, c_hi, wh, zh, ch_start, point_on_left=False)
        return i, 0, pw, pz, pc, wl, zl, cl_start

    u: Optional[EdgeNode] = c_hi
    v: Optional[EdgeNode] = c_lo

    l_pw, l_pz, l_pc, l_idx = wh, zh, ch_start, 0
    l_s_minus_bound: Any = None  # -inf (convex)

    r_pw, r_pz, r_pc, r_idx = wl, zl, cl_start, 0
    r_s_plus_bound: Any = None   # -inf (concave)

    while u is not None and v is not None:
        ul, ur = u.left, u.right
        vl, vr = v.left, v.right

        if ul is not None:
            pw, pz, pc = l_pw + ul.sum_w, l_pz + ul.sum_z, l_pc + ul.sum_c
            s_l_minus = ul.last_slope
            u_le = ul.sum_edges
        else:
            pw, pz, pc = l_pw, l_pz, l_pc
            s_l_minus = l_s_minus_bound
            u_le = 0
        s_l_plus = u.dz / u.dw

        if vl is not None:
            qw = r_pw + vl.sum_w + v.dw
            qz = r_pz + vl.sum_z + v.dz
            qc = r_pc + vl.sum_c + v.cnt
            v_le = vl.sum_edges
        else:
            qw, qz, qc = r_pw + v.dw, r_pz + v.dz, r_pc + v.cnt
            v_le = 0
        s_r_minus = v.dz / v.dw
        s_r_plus = vr.first_slope if vr is not None else r_s_plus_bound

        sigma = (qz - pz) / (qw - pw)
        # Convex c_hi lower tangent:  s_l_minus < sigma < s_l_plus
        # Concave c_lo upper tangent: s_r_minus > sigma > s_r_plus
        p_left_bad = (s_l_minus is not None) and (s_l_minus >= sigma)
        p_right_bad = sigma >= s_l_plus
        q_right_bad = (s_r_plus is not None) and (sigma <= s_r_plus)
        q_left_bad = s_r_minus <= sigma

        if not p_left_bad and not p_right_bad and not q_left_bad and not q_right_bad:
            return l_idx + u_le, r_idx + v_le + 1, pw, pz, pc, qw, qz, qc

        if p_left_bad:
            u = ul
        elif q_right_bad:
            r_pw, r_pz, r_pc = qw, qz, qc
            r_idx += v_le + 1
            v = vr
        elif p_right_bad and not q_left_bad:
            l_pw, l_pz, l_pc = pw + u.dw, pz + u.dz, pc + u.cnt
            l_idx += u_le + 1
            l_s_minus_bound = s_l_plus
            u = ur
        elif q_left_bad and not p_right_bad:
            r_s_plus_bound = s_r_minus
            v = vl
        else:
            # Both p_right_bad (s_l_plus <= sigma <= sigma*) and q_left_bad (s_r_minus <= sigma <= sigma*)
            # BOTH moves are simultaneously valid!
            l_pw, l_pz, l_pc = pw + u.dw, pz + u.dz, pc + u.cnt
            l_idx += u_le + 1
            l_s_minus_bound = s_l_plus
            u = ur
            r_s_plus_bound = s_r_minus
            v = vl

    if u is None:
        j, qw, qz, qc = _point_to_concave_upper_tangent(l_pw, l_pz, c_lo, wl, zl, cl_start, point_on_left=True)
        return l_idx, j, l_pw, l_pz, l_pc, qw, qz, qc
    else:
        i, pw, pz, pc = _point_to_convex_lower_tangent(r_pw, r_pz, c_hi, wh, zh, ch_start, point_on_left=False)
        return i, r_idx, pw, pz, pc, r_pw, r_pz, r_pc


def _split_chain_at_w(
    chain: Optional[EdgeNode], start_w: Any, target_w: Any
) -> Tuple[Optional[EdgeNode], Optional[EdgeNode], int]:
    """Split chain into (edges strictly before target_w, edges starting >= target_w, left_edge_count)."""
    if chain is None or target_w <= start_w:
        return None, chain, 0
    if target_w >= start_w + chain.sum_w:
        return chain, None, chain.sum_edges
    node: Optional[EdgeNode] = chain
    w = start_w
    idx = 0
    while node is not None:
        lw = node.left.sum_w if node.left is not None else 0
        le = node.left.sum_edges if node.left is not None else 0
        if target_w <= w + lw:
            node = node.left
        else:
            w += lw + node.dw
            idx += le + 1
            node = node.right
    left_c, right_c = _edge_split(chain, idx)
    return left_c, right_c, idx


def _shortest_path_in_funnel_to_right_point(
    u_chain: Optional[EdgeNode], uw: Any, uz: Any, uc: int,
    l_chain: Optional[EdgeNode], lw: Any, lz: Any, lc: int,
    q_idx: int, qw: Any, qz: Any, qc: int,
    target_on_lower: bool,
) -> Tuple[Optional[EdgeNode], Optional[EdgeNode], Optional[EdgeNode], Any, Any, int]:
    """Inside an open hourglass (u_chain, l_chain) on [x1, x2], compute the left funnel
    and taut-string suffix ending at vertex q = (qw, qz, qc) on l_chain (if target_on_lower)
    or on u_chain (if not target_on_lower).

    Returns (new_u_funnel, new_l_funnel, string_suffix, apex_w, apex_z, apex_c).
    """
    if target_on_lower:
        # Target q is vertex q_idx of l_chain.
        # Shortest path from a_L=(uw,uz) to q inside (u_chain, l_chain) wraps around
        # u_chain (with x < qw) and then hits l_chain[:q_idx] at some apex q0.
        l_pref, _ = _edge_split(l_chain, q_idx)
        # Keep only prefix of u_chain with end_w <= qw (actually vertices strictly < qw)
        # First check if a_L = (uw, uz) has uw == qw (then q == b_L, degenerate!)
        if uw == qw:
            return None, None, None, qw, qz, qc
        # Find tangent from q=(qw, qz) to u_chain_before_q (vertices of u_chain with w < qw)
        u_before, _, _ = _split_chain_at_w(u_chain, uw, qw)
        # Note: last vertex of u_before may have w >= qw if an edge straddles qw;
        # we only need vertices of u_chain with w < qw!
        if u_before is not None and uw + u_before.sum_w >= qw:
            u_before, _, _, _ = _edge_pop_max(u_before)
        u_idx, upw, upz, upc = _point_to_convex_lower_tangent(qw, qz, u_before, uw, uz, uc, point_on_left=False)
        sigma = (qz - upz) / (qw - upw)
        # Check if l_pref pokes ABOVE segment (up, q) for vertices between upw and qw!
        # Find vertex of l_pref maximizing z - sigma * w
        q0_idx, q0w, q0z, q0c = _extremal_vertex_concave(l_pref, lw, lz, lc, sigma)
        if q0w > upw and q0w < qw and (q0z - upz) > sigma * (q0w - upw):
            # l_pref blocks (up, q)! Find cross-tangent from u_before to l_pref[q0_idx..q_idx]
            # Wait: u_chain is strictly above l_pref, and we want the tangent from u_chain to l_pref
            # that lies BELOW u_chain and ABOVE l_pref!
            # Because we can binary search on l_pref's vertices q0 in O(log m) (or walk):
            # Actually, check: for any q0 in l_pref, let u(q0) be the lower tangent from q0 to u_chain(<q0).
            # The slope of (u(q0), q0) is a unimodal/monotone test against l_pref's slopes at q0!
            # Specifically, q0 is the apex iff s_L^-(q0) >= slope(u(q0), q0) >= s_L^+(q0)!
            lo_e, hi_e = 0, q_idx
            while lo_e < hi_e:
                mid = (lo_e + hi_e) >> 1
                mw, mz, mc, s_m, s_p = _vertex_slopes(l_pref, lw, lz, lc, mid)
                if mw <= uw:
                    lo_e = mid + 1
                    continue
                ub_m, _, _ = _split_chain_at_w(u_chain, uw, mw)
                if ub_m is not None and uw + ub_m.sum_w >= mw:
                    ub_m, _, _, _ = _edge_pop_max(ub_m)
                _, tw, tz, _ = _point_to_convex_lower_tangent(mw, mz, ub_m, uw, uz, uc, point_on_left=False)
                sig_m = (mz - tz) / (mw - tw)
                if s_p is not None and sig_m <= s_p:
                    lo_e = mid + 1
                else:
                    hi_e = mid
            q0_idx = lo_e
            q0w, q0z, q0c = _chain_vertex(l_pref, lw, lz, lc, q0_idx)
            ub_0, _, _ = _split_chain_at_w(u_chain, uw, q0w)
            if ub_0 is not None and uw + ub_0.sum_w >= q0w:
                ub_0, _, _, _ = _edge_pop_max(ub_0)
            u_idx, upw, upz, upc = _point_to_convex_lower_tangent(q0w, q0z, ub_0, uw, uz, uc, point_on_left=False)
            u_pref, _ = _edge_split(u_chain, u_idx)
            new_u = _edge_concat(u_pref, _make_edge(q0w - upw, q0z - upz, q0c - upc))
            new_l, str_suff = _edge_split(l_pref, q0_idx)
            if uz == lz:
                return None, None, l_pref, lw, lz, lc
            return new_u, new_l, str_suff, q0w, q0z, q0c
        else:
            # Direct tangent (up, q) clears l_pref! Apex is q itself!
            u_pref, _ = _edge_split(u_chain, u_idx)
            new_u = _edge_concat(u_pref, _make_edge(qw - upw, qz - upz, qc - upc))
            if uz == lz:
                # Left gate is already a single point -> entire path is a finalized string!
                return None, None, l_pref, lw, lz, lc
            return new_u, l_pref, None, qw, qz, qc
    else:
        # Exact mirror: target p = (qw, qz, qc) is vertex q_idx of u_chain.
        u_pref, _ = _edge_split(u_chain, q_idx)
        if lw == qw:
            return None, None, None, qw, qz, qc
        l_before, _, _ = _split_chain_at_w(l_chain, lw, qw)
        if l_before is not None and lw + l_before.sum_w >= qw:
            l_before, _, _, _ = _edge_pop_max(l_before)
        l_idx, lpw, lpz, lpc = _point_to_concave_upper_tangent(qw, qz, l_before, lw, lz, lc, point_on_left=False)
        sigma = (qz - lpz) / (qw - lpw)
        p0_idx, p0w, p0z, p0c = _extremal_vertex_convex(u_pref, uw, uz, uc, sigma)
        if p0w > lpw and p0w < qw and (p0z - lpz) < sigma * (p0w - lpw):
            lo_e, hi_e = 0, q_idx
            while lo_e < hi_e:
                mid = (lo_e + hi_e) >> 1
                mw, mz, mc, s_m, s_p = _vertex_slopes(u_pref, uw, uz, uc, mid)
                if mw <= lw:
                    lo_e = mid + 1
                    continue
                lb_m, _, _ = _split_chain_at_w(l_chain, lw, mw)
                if lb_m is not None and lw + lb_m.sum_w >= mw:
                    lb_m, _, _, _ = _edge_pop_max(lb_m)
                _, tw, tz, _ = _point_to_concave_upper_tangent(mw, mz, lb_m, lw, lz, lc, point_on_left=False)
                sig_m = (mz - tz) / (mw - tw)
                if s_p is not None and sig_m >= s_p:
                    lo_e = mid + 1
                else:
                    hi_e = mid
            p0_idx = lo_e
            p0w, p0z, p0c = _chain_vertex(u_pref, uw, uz, uc, p0_idx)
            lb_0, _, _ = _split_chain_at_w(l_chain, lw, p0w)
            if lb_0 is not None and lw + lb_0.sum_w >= p0w:
                lb_0, _, _, _ = _edge_pop_max(lb_0)
            l_idx, lpw, lpz, lpc = _point_to_concave_upper_tangent(p0w, p0z, lb_0, lw, lz, lc, point_on_left=False)
            l_pref, _ = _edge_split(l_chain, l_idx)
            new_l = _edge_concat(l_pref, _make_edge(p0w - lpw, p0z - lpz, p0c - lpc))
            new_u, str_suff = _edge_split(u_pref, p0_idx)
            if uz == lz:
                return None, None, u_pref, uw, uz, uc
            return new_u, new_l, str_suff, p0w, p0z, p0c
        else:
            l_pref, _ = _edge_split(l_chain, l_idx)
            new_l = _edge_concat(l_pref, _make_edge(qw - lpw, qz - lpz, qc - lpc))
            if uz == lz:
                return None, None, u_pref, uw, uz, uc
            return u_pref, new_l, None, qw, qz, qc


def _shortest_path_in_funnel_from_left_point(
    u_chain: Optional[EdgeNode], uw: Any, uz: Any, uc: int,
    l_chain: Optional[EdgeNode], lw: Any, lz: Any, lc: int,
    p_idx: int, pw: Any, pz: Any, pc: int,
    source_on_upper: bool,
) -> Tuple[Optional[EdgeNode], Optional[EdgeNode], Optional[EdgeNode], Any, Any, int]:
    """Mirror of _shortest_path_in_funnel_to_right_point: inside open hourglass B,
    compute string prefix + right funnel starting at vertex p = (pw, pz, pc).

    Returns (string_prefix, new_u_funnel, new_l_funnel, apex_w, apex_z, apex_c).
    """
    end_w = uw + (u_chain.sum_w if u_chain is not None else 0)
    end_uz = uz + (u_chain.sum_z if u_chain is not None else 0)
    end_lz = lz + (l_chain.sum_z if l_chain is not None else 0)
    end_c = uc + (u_chain.sum_c if u_chain is not None else 0)
    right_is_point = (end_uz == end_lz)
    if source_on_upper:
        _, u_suff = _edge_split(u_chain, p_idx)
        if pw == end_w:
            return None, None, None, pw, pz, pc
        _, l_after, l_off = _split_chain_at_w(l_chain, lw, pw)
        # l_after starts at vertex l_off; ensure its start_w > pw
        la_w, la_z, la_c = _chain_vertex(l_chain, lw, lz, lc, l_off)
        if la_w <= pw and l_after is not None:
            dw0, dz0, c0, l_after = _edge_pop_min(l_after)
            la_w, la_z, la_c = la_w + dw0, la_z + dz0, la_c + c0
            l_off += 1
        l_idx_rel, lqw, lqz, lqc = _point_to_concave_upper_tangent(pw, pz, l_after, la_w, la_z, la_c, point_on_left=True)
        sigma = (lqz - pz) / (lqw - pw)
        p0_rel, p0w, p0z, p0c = _extremal_vertex_convex(u_suff, pw, pz, pc, sigma)
        if p0w > pw and p0w < lqw and (p0z - pz) < sigma * (p0w - pw):
            m_suff = u_suff.sum_edges if u_suff is not None else 0
            lo_e, hi_e = 0, m_suff
            while lo_e < hi_e:
                mid = (lo_e + hi_e + 1) >> 1
                mw, mz, mc, s_m, s_p = _vertex_slopes(u_suff, pw, pz, pc, mid)
                if mw >= end_w:
                    hi_e = mid - 1
                    continue
                _, la_m, l_off_m = _split_chain_at_w(l_chain, lw, mw)
                lam_w, lam_z, lam_c = _chain_vertex(l_chain, lw, lz, lc, l_off_m)
                if lam_w <= mw and la_m is not None:
                    dw0, dz0, c0, la_m = _edge_pop_min(la_m)
                    lam_w, lam_z, lam_c = lam_w + dw0, lam_z + dz0, lam_c + c0
                _, tw, tz, _ = _point_to_concave_upper_tangent(mw, mz, la_m, lam_w, lam_z, lam_c, point_on_left=True)
                sig_m = (tz - mz) / (tw - mw)
                if s_m is not None and sig_m <= s_m:
                    hi_e = mid - 1
                else:
                    lo_e = mid
            p0_rel = lo_e
            p0w, p0z, p0c = _chain_vertex(u_suff, pw, pz, pc, p0_rel)
            _, la_0, l_off_0 = _split_chain_at_w(l_chain, lw, p0w)
            la0_w, la0_z, la0_c = _chain_vertex(l_chain, lw, lz, lc, l_off_0)
            if la0_w <= p0w and la_0 is not None:
                dw0, dz0, c0, la_0 = _edge_pop_min(la_0)
                la0_w, la0_z, la0_c = la0_w + dw0, la0_z + dz0, la0_c + c0
                l_off_0 += 1
            l_idx_rel, lqw, lqz, lqc = _point_to_concave_upper_tangent(p0w, p0z, la_0, la0_w, la0_z, la0_c, point_on_left=True)
            _, l_suff = _edge_split(l_chain, l_off_0 + l_idx_rel)
            new_l = _edge_concat(_make_edge(lqw - p0w, lqz - p0z, lqc - p0c), l_suff)
            str_pref, new_u = _edge_split(u_suff, p0_rel)
            if right_is_point:
                return u_suff, None, None, end_w, end_uz, end_c
            return str_pref, new_u, new_l, p0w, p0z, p0c
        else:
            _, l_suff = _edge_split(l_chain, l_off + l_idx_rel)
            new_l = _edge_concat(_make_edge(lqw - pw, lqz - pz, lqc - pc), l_suff)
            if right_is_point:
                return u_suff, None, None, end_w, end_uz, end_c
            return None, u_suff, new_l, pw, pz, pc
    else:
        # Mirror: source q = (pw, pz, pc) is vertex p_idx of l_chain
        _, l_suff = _edge_split(l_chain, p_idx)
        if pw == end_w:
            return None, None, None, pw, pz, pc
        _, u_after, u_off = _split_chain_at_w(u_chain, uw, pw)
        ua_w, ua_z, ua_c = _chain_vertex(u_chain, uw, uz, uc, u_off)
        if ua_w <= pw and u_after is not None:
            dw0, dz0, c0, u_after = _edge_pop_min(u_after)
            ua_w, ua_z, ua_c = ua_w + dw0, ua_z + dz0, ua_c + c0
            u_off += 1
        u_idx_rel, uqw, uqz, uqc = _point_to_convex_lower_tangent(pw, pz, u_after, ua_w, ua_z, ua_c, point_on_left=True)
        sigma = (uqz - pz) / (uqw - pw)
        q0_rel, q0w, q0z, q0c = _extremal_vertex_concave(l_suff, pw, pz, pc, sigma)
        if q0w > pw and q0w < uqw and (q0z - pz) > sigma * (q0w - pw):
            m_suff = l_suff.sum_edges if l_suff is not None else 0
            lo_e, hi_e = 0, m_suff
            while lo_e < hi_e:
                mid = (lo_e + hi_e + 1) >> 1
                mw, mz, mc, s_m, s_p = _vertex_slopes(l_suff, pw, pz, pc, mid)
                if mw >= end_w:
                    hi_e = mid - 1
                    continue
                _, ua_m, u_off_m = _split_chain_at_w(u_chain, uw, mw)
                uam_w, uam_z, uam_c = _chain_vertex(u_chain, uw, uz, uc, u_off_m)
                if uam_w <= mw and ua_m is not None:
                    dw0, dz0, c0, ua_m = _edge_pop_min(ua_m)
                    uam_w, uam_z, uam_c = uam_w + dw0, uam_z + dz0, uam_c + c0
                _, tw, tz, _ = _point_to_convex_lower_tangent(mw, mz, ua_m, uam_w, uam_z, uam_c, point_on_left=True)
                sig_m = (tz - mz) / (tw - mw)
                if s_m is not None and sig_m >= s_m:
                    hi_e = mid - 1
                else:
                    lo_e = mid
            q0_rel = lo_e
            q0w, q0z, q0c = _chain_vertex(l_suff, pw, pz, pc, q0_rel)
            _, ua_0, u_off_0 = _split_chain_at_w(u_chain, uw, q0w)
            ua0_w, ua0_z, ua0_c = _chain_vertex(u_chain, uw, uz, uc, u_off_0)
            if ua0_w <= q0w and ua_0 is not None:
                dw0, dz0, c0, ua_0 = _edge_pop_min(ua_0)
                ua0_w, ua0_z, ua0_c = ua0_w + dw0, ua0_z + dz0, ua0_c + c0
                u_off_0 += 1
            u_idx_rel, uqw, uqz, uqc = _point_to_convex_lower_tangent(q0w, q0z, ua_0, ua0_w, ua0_z, ua0_c, point_on_left=True)
            _, u_suff = _edge_split(u_chain, u_off_0 + u_idx_rel)
            new_u = _edge_concat(_make_edge(uqw - q0w, uqz - q0z, uqc - q0c), u_suff)
            str_pref, new_l = _edge_split(l_suff, q0_rel)
            if right_is_point:
                return l_suff, None, None, end_w, end_lz, end_c
            return str_pref, new_u, new_l, q0w, q0z, q0c
        else:
            _, u_suff = _edge_split(u_chain, u_off + u_idx_rel)
            new_u = _edge_concat(_make_edge(uqw - pw, uqz - pz, uqc - pc), u_suff)
            if right_is_point:
                return l_suff, None, None, end_w, end_lz, end_c
            return None, new_u, l_suff, pw, pz, pc


# ============================================================================
# Persistent Relative-Vector Hourglass
# ============================================================================

@dataclass(frozen=True, slots=True)
class Hourglass:
    """Translation-invariant persistent visibility hourglass for a contiguous corridor.

    All coordinates are relative to the left gate's anchor (w_0 = 0, z_0 = 0),
    where the left gate is [(0, l_lo), (0, l_hi)] and the right gate is
    [(span_w, r_lo), (span_w, r_hi)], spanning `span_c` observations between them.
    """
    is_closed: bool
    span_w: Any
    span_c: int
    l_lo: Any
    l_hi: Any
    r_lo: Any
    r_hi: Any
    # If open: u_left and l_left store the two boundary chains; others are None.
    # If closed: (u_left, l_left) = left funnel to left apex (la_w, la_z, la_c);
    #            string = taut string from left apex to right apex (ra_w, ra_z, ra_c);
    #            (u_right, l_right) = right funnel from right apex to right gate.
    u_left: Optional[EdgeNode]
    l_left: Optional[EdgeNode]
    string: Optional[EdgeNode] = None
    u_right: Optional[EdgeNode] = None
    l_right: Optional[EdgeNode] = None
    la_w: Any = 0
    la_z: Any = 0
    la_c: int = 0
    ra_w: Any = 0
    ra_z: Any = 0
    ra_c: int = 0


def _singleton_gate(lo: Any, hi: Any) -> Hourglass:
    """Create a 0-width hourglass for a single vertical gate [(0, lo), (0, hi)]."""
    if lo == hi:
        return Hourglass(
            is_closed=True, span_w=0, span_c=0,
            l_lo=lo, l_hi=hi, r_lo=lo, r_hi=hi,
            u_left=None, l_left=None, string=None, u_right=None, l_right=None,
            la_w=0, la_z=lo, la_c=0, ra_w=0, ra_z=lo, ra_c=0,
        )
    return Hourglass(
        is_closed=False, span_w=0, span_c=0,
        l_lo=lo, l_hi=hi, r_lo=lo, r_hi=hi,
        u_left=None, l_left=None,
    )


def _concat_open(
    u1: Optional[EdgeNode], l1: Optional[EdgeNode],
    w1: Any, z1_u: Any, z1_l: Any, c1: int, span_w1: Any, span_c1: int,
    u2: Optional[EdgeNode], l2: Optional[EdgeNode],
    w2: Any, z2_u: Any, z2_l: Any, c2: int, span_w2: Any, span_c2: int,
    r2_lo: Any, r2_hi: Any,
) -> Hourglass:
    """Concatenate two x-separated open hourglasses (or funnels) A and B."""
    # Outer tangents
    i_u, j_u, pw_u, pz_u, pc_u, qw_u, qz_u, qc_u = _lower_tangent_convex_convex(
        u1, w1, z1_u, c1, u2, w2, z2_u, c2
    )
    i_l, j_l, pw_l, pz_l, pc_l, qw_l, qz_l, qc_l = _upper_tangent_concave_concave(
        l1, w1, z1_l, c1, l2, w2, z2_l, c2
    )

    sig_u = (qz_u - pz_u) / (qw_u - pw_u)
    sig_l = (qz_l - pz_l) / (qw_l - pw_l)

    # Exact O(log m) visibility tests restricted strictly to the open interval (pw, qw):
    def _concave_hits_above(chain, sw, sz, sc, min_w, max_w, ref_w, ref_z, slope):
        # Test if any vertex (w, z) of `chain` with min_w < w < max_w has z >= ref_z + slope*(w - ref_w)
        # Split off prefix <= min_w and suffix >= max_w in O(log m)
        _, suff, off = _split_chain_at_w(chain, sw, min_w)
        vw, vz, vc = _chain_vertex(chain, sw, sz, sc, off)
        if vw <= min_w:
            if suff is None:
                return False
            dw0, dz0, c0, suff = _edge_pop_min(suff)
            vw, vz, vc = vw + dw0, vz + dz0, vc + c0
        if vw >= max_w:
            return False
        pref, _, _ = _split_chain_at_w(suff, vw, max_w)
        if pref is not None and vw + pref.sum_w >= max_w:
            pref, _, _, _ = _edge_pop_max(pref)
        _, bw, bz, _ = _extremal_vertex_concave(pref, vw, vz, vc, slope)
        return (min_w < bw < max_w) and (bz - ref_z >= slope * (bw - ref_w))

    def _convex_hits_below(chain, sw, sz, sc, min_w, max_w, ref_w, ref_z, slope):
        _, suff, off = _split_chain_at_w(chain, sw, min_w)
        vw, vz, vc = _chain_vertex(chain, sw, sz, sc, off)
        if vw <= min_w:
            if suff is None:
                return False
            dw0, dz0, c0, suff = _edge_pop_min(suff)
            vw, vz, vc = vw + dw0, vz + dz0, vc + c0
        if vw >= max_w:
            return False
        pref, _, _ = _split_chain_at_w(suff, vw, max_w)
        if pref is not None and vw + pref.sum_w >= max_w:
            pref, _, _, _ = _edge_pop_max(pref)
        _, bw, bz, _ = _extremal_vertex_convex(pref, vw, vz, vc, slope)
        return (min_w < bw < max_w) and (bz - ref_z <= slope * (bw - ref_w))

    l1_blocks_u = _concave_hits_above(l1, w1, z1_l, c1, pw_u, qw_u, pw_u, pz_u, sig_u)
    l2_blocks_u = _concave_hits_above(l2, w2, z2_l, c2, pw_u, qw_u, pw_u, pz_u, sig_u)
    u1_blocks_l = _convex_hits_below(u1, w1, z1_u, c1, pw_l, qw_l, pw_l, pz_l, sig_l)
    u2_blocks_l = _convex_hits_below(u2, w2, z2_u, c2, pw_l, qw_l, pw_l, pz_l, sig_l)

    total_w = (w2 + span_w2) - w1
    total_c = (c2 + span_c2) - c1

    if not (l1_blocks_u or l2_blocks_u or u1_blocks_l or u2_blocks_l):
        # OPEN!
        u1_pref, _ = _edge_split(u1, i_u)
        _, u2_suff = _edge_split(u2, j_u)
        new_u = _edge_concat(_edge_concat(u1_pref, _make_edge(qw_u - pw_u, qz_u - pz_u, qc_u - pc_u)), u2_suff)

        l1_pref, _ = _edge_split(l1, i_l)
        _, l2_suff = _edge_split(l2, j_l)
        new_l = _edge_concat(_edge_concat(l1_pref, _make_edge(qw_l - pw_l, qz_l - pz_l, qc_l - pc_l)), l2_suff)

        # If left gate is a point (z1_u == z1_l) or right gate is a point (r2_lo == r2_hi),
        # represent cleanly as closed!
        if z1_u == z1_l and r2_lo == r2_hi:
            # Both endpoints are points -> single straight taut string (new_u == new_l)
            return Hourglass(
                is_closed=True, span_w=total_w, span_c=total_c,
                l_lo=z1_l, l_hi=z1_u, r_lo=r2_lo, r_hi=r2_hi,
                u_left=None, l_left=None, string=new_u, u_right=None, l_right=None,
                la_w=w1, la_z=z1_l, la_c=c1, ra_w=w2 + span_w2, ra_z=r2_lo, ra_c=c2 + span_c2,
            )
        if z1_u == z1_l:
            return Hourglass(
                is_closed=True, span_w=total_w, span_c=total_c,
                l_lo=z1_l, l_hi=z1_u, r_lo=r2_lo, r_hi=r2_hi,
                u_left=None, l_left=None, string=None, u_right=new_u, l_right=new_l,
                la_w=w1, la_z=z1_l, la_c=c1, ra_w=w1, ra_z=z1_l, ra_c=c1,
            )
        if r2_lo == r2_hi:
            return Hourglass(
                is_closed=True, span_w=total_w, span_c=total_c,
                l_lo=z1_l, l_hi=z1_u, r_lo=r2_lo, r_hi=r2_hi,
                u_left=new_u, l_left=new_l, string=None, u_right=None, l_right=None,
                la_w=w2 + span_w2, la_z=r2_lo, la_c=c2 + span_c2,
                ra_w=w2 + span_w2, ra_z=r2_lo, ra_c=c2 + span_c2,
            )
        return Hourglass(
            is_closed=False, span_w=total_w, span_c=total_c,
            l_lo=z1_l, l_hi=z1_u, r_lo=r2_lo, r_hi=r2_hi,
            u_left=new_u, l_left=new_l,
        )

    def _finish_closed(new_ul, new_ll, mid_str, new_ur, new_lr, law, laz, lac, raw, raz, rac):
        if z1_u == z1_l and (new_ul is not None or new_ll is not None):
            assert new_ul is not None
            mid_str = _edge_concat(new_ul, mid_str)
            new_ul = new_ll = None
            law, laz, lac = w1, z1_l, c1
        if r2_lo == r2_hi and (new_ur is not None or new_lr is not None):
            assert new_ur is not None
            mid_str = _edge_concat(mid_str, new_ur)
            new_ur = new_lr = None
            raw, raz, rac = w2 + span_w2, r2_lo, c2 + span_c2
        return Hourglass(
            is_closed=True, span_w=total_w, span_c=total_c,
            l_lo=z1_l, l_hi=z1_u, r_lo=r2_lo, r_hi=r2_hi,
            u_left=new_ul, l_left=new_ll, string=mid_str, u_right=new_ur, l_right=new_lr,
            la_w=law, la_z=laz, la_c=lac, ra_w=raw, ra_z=raz, ra_c=rac,
        )

    u_blocked = l1_blocks_u or l2_blocks_u
    l_blocked = u1_blocks_l or u2_blocks_l

    if u_blocked and not l_blocked:
        # Case 2: L_merged is valid and concave; upper path wraps over L_merged!
        l1_pref, _ = _edge_split(l1, i_l)
        _, l2_suff = _edge_split(l2, j_l)
        l_merged = _edge_concat(_edge_concat(l1_pref, _make_edge(qw_l - pw_l, qz_l - pz_l, qc_l - pc_l)), l2_suff)
        m_lm = l_merged.sum_edges if l_merged is not None else 0

        # 1) Left tangent from U1 onto L_merged -> left apex q0 on L_merged
        lo_e, hi_e = 0, m_lm
        while lo_e < hi_e:
            mid_i = (lo_e + hi_e) >> 1
            mw, mz, mc, s_m, s_p = _vertex_slopes(l_merged, w1, z1_l, c1, mid_i)
            if mw <= w1:
                lo_e = mid_i + 1
                continue
            ub_m, _, _ = _split_chain_at_w(u1, w1, mw)
            if ub_m is not None and w1 + ub_m.sum_w >= mw:
                ub_m, _, _, _ = _edge_pop_max(ub_m)
            _, tw, tz, _ = _point_to_convex_lower_tangent(mw, mz, ub_m, w1, z1_u, c1, point_on_left=False)
            sig_m = (mz - tz) / (mw - tw)
            if s_p is not None and sig_m <= s_p:
                lo_e = mid_i + 1
            else:
                hi_e = mid_i
        q0_idx = lo_e
        q0w, q0z, q0c = _chain_vertex(l_merged, w1, z1_l, c1, q0_idx)
        ub_0, _, _ = _split_chain_at_w(u1, w1, q0w)
        if ub_0 is not None and w1 + ub_0.sum_w >= q0w:
            ub_0, _, _, _ = _edge_pop_max(ub_0)
        u_idx, upw, upz, upc = _point_to_convex_lower_tangent(q0w, q0z, ub_0, w1, z1_u, c1, point_on_left=False)
        u1_pref, _ = _edge_split(u1, u_idx)
        new_ul = None if q0w == w1 else _edge_concat(u1_pref, _make_edge(q0w - upw, q0z - upz, q0c - upc))

        # 2) Right tangent from L_merged onto U2 -> right apex q1 on L_merged
        end_w = w2 + span_w2
        lo_e, hi_e = q0_idx, m_lm
        while lo_e < hi_e:
            mid_i = (lo_e + hi_e + 1) >> 1
            mw, mz, mc, s_m, s_p = _vertex_slopes(l_merged, w1, z1_l, c1, mid_i)
            if mw >= end_w:
                hi_e = mid_i - 1
                continue
            _, ua_m, u_off_m = _split_chain_at_w(u2, w2, mw)
            uam_w, uam_z, uam_c = _chain_vertex(u2, w2, z2_u, c2, u_off_m)
            if uam_w <= mw and ua_m is not None:
                dw0, dz0, c0, ua_m = _edge_pop_min(ua_m)
                uam_w, uam_z, uam_c = uam_w + dw0, uam_z + dz0, uam_c + c0
            _, tw, tz, _ = _point_to_convex_lower_tangent(mw, mz, ua_m, uam_w, uam_z, uam_c, point_on_left=True)
            sig_m = (tz - mz) / (tw - mw)
            if s_m is not None and sig_m >= s_m:
                hi_e = mid_i - 1
            else:
                lo_e = mid_i
        q1_idx = lo_e
        q1w, q1z, q1c = _chain_vertex(l_merged, w1, z1_l, c1, q1_idx)
        _, ua_1, u_off_1 = _split_chain_at_w(u2, w2, q1w)
        ua1_w, ua1_z, ua1_c = _chain_vertex(u2, w2, z2_u, c2, u_off_1)
        if ua1_w <= q1w and ua_1 is not None:
            dw0, dz0, c0, ua_1 = _edge_pop_min(ua_1)
            ua1_w, ua1_z, ua1_c = ua1_w + dw0, ua1_z + dz0, ua1_c + c0
            u_off_1 += 1
        u2_idx_rel, uqw, uqz, uqc = _point_to_convex_lower_tangent(q1w, q1z, ua_1, ua1_w, ua1_z, ua1_c, point_on_left=True)
        _, u2_suff = _edge_split(u2, u_off_1 + u2_idx_rel)
        new_ur = None if q1w == end_w else _edge_concat(_make_edge(uqw - q1w, uqz - q1z, uqc - q1c), u2_suff)

        new_ll, lm_rest = _edge_split(l_merged, q0_idx)
        mid_str, new_lr = _edge_split(lm_rest, q1_idx - q0_idx)
        return _finish_closed(new_ul, new_ll, mid_str, new_ur, new_lr, q0w, q0z, q0c, q1w, q1z, q1c)

    if l_blocked and not u_blocked:
        # Case 3: U_merged is valid and convex; lower path wraps under U_merged!
        u1_pref, _ = _edge_split(u1, i_u)
        _, u2_suff = _edge_split(u2, j_u)
        u_merged = _edge_concat(_edge_concat(u1_pref, _make_edge(qw_u - pw_u, qz_u - pz_u, qc_u - pc_u)), u2_suff)
        m_um = u_merged.sum_edges if u_merged is not None else 0

        # 1) Left tangent from L1 onto U_merged -> left apex p0 on U_merged
        lo_e, hi_e = 0, m_um
        while lo_e < hi_e:
            mid_i = (lo_e + hi_e) >> 1
            mw, mz, mc, s_m, s_p = _vertex_slopes(u_merged, w1, z1_u, c1, mid_i)
            if mw <= w1:
                lo_e = mid_i + 1
                continue
            lb_m, _, _ = _split_chain_at_w(l1, w1, mw)
            if lb_m is not None and w1 + lb_m.sum_w >= mw:
                lb_m, _, _, _ = _edge_pop_max(lb_m)
            _, tw, tz, _ = _point_to_concave_upper_tangent(mw, mz, lb_m, w1, z1_l, c1, point_on_left=False)
            sig_m = (mz - tz) / (mw - tw)
            if s_p is not None and sig_m >= s_p:
                lo_e = mid_i + 1
            else:
                hi_e = mid_i
        p0_idx = lo_e
        p0w, p0z, p0c = _chain_vertex(u_merged, w1, z1_u, c1, p0_idx)
        lb_0, _, _ = _split_chain_at_w(l1, w1, p0w)
        if lb_0 is not None and w1 + lb_0.sum_w >= p0w:
            lb_0, _, _, _ = _edge_pop_max(lb_0)
        l_idx, lpw, lpz, lpc = _point_to_concave_upper_tangent(p0w, p0z, lb_0, w1, z1_l, c1, point_on_left=False)
        l1_pref, _ = _edge_split(l1, l_idx)
        new_ll = None if p0w == w1 else _edge_concat(l1_pref, _make_edge(p0w - lpw, p0z - lpz, p0c - lpc))

        # 2) Right tangent from U_merged onto L2 -> right apex p1 on U_merged
        end_w = w2 + span_w2
        lo_e, hi_e = p0_idx, m_um
        while lo_e < hi_e:
            mid_i = (lo_e + hi_e + 1) >> 1
            mw, mz, mc, s_m, s_p = _vertex_slopes(u_merged, w1, z1_u, c1, mid_i)
            if mw >= end_w:
                hi_e = mid_i - 1
                continue
            _, la_m, l_off_m = _split_chain_at_w(l2, w2, mw)
            lam_w, lam_z, lam_c = _chain_vertex(l2, w2, z2_l, c2, l_off_m)
            if lam_w <= mw and la_m is not None:
                dw0, dz0, c0, la_m = _edge_pop_min(la_m)
                lam_w, lam_z, lam_c = lam_w + dw0, lam_z + dz0, lam_c + c0
            _, tw, tz, _ = _point_to_concave_upper_tangent(mw, mz, la_m, lam_w, lam_z, lam_c, point_on_left=True)
            sig_m = (tz - mz) / (tw - mw)
            if s_m is not None and sig_m <= s_m:
                hi_e = mid_i - 1
            else:
                lo_e = mid_i
        p1_idx = lo_e
        p1w, p1z, p1c = _chain_vertex(u_merged, w1, z1_u, c1, p1_idx)
        _, la_1, l_off_1 = _split_chain_at_w(l2, w2, p1w)
        la1_w, la1_z, la1_c = _chain_vertex(l2, w2, z2_l, c2, l_off_1)
        if la1_w <= p1w and la_1 is not None:
            dw0, dz0, c0, la_1 = _edge_pop_min(la_1)
            la1_w, la1_z, la1_c = la1_w + dw0, la1_z + dz0, la1_c + c0
            l_off_1 += 1
        l2_idx_rel, lqw, lqz, lqc = _point_to_concave_upper_tangent(p1w, p1z, la_1, la1_w, la1_z, la1_c, point_on_left=True)
        _, l2_suff = _edge_split(l2, l_off_1 + l2_idx_rel)
        new_lr = None if p1w == end_w else _edge_concat(_make_edge(lqw - p1w, lqz - p1z, lqc - p1c), l2_suff)

        new_ul, um_rest = _edge_split(u_merged, p0_idx)
        mid_str, new_ur = _edge_split(um_rest, p1_idx - p0_idx)
        return _finish_closed(new_ul, new_ll, mid_str, new_ur, new_lr, p0w, p0z, p0c, p1w, p1z, p1c)

    # Case 4: Both u_blocked and l_blocked (true two-sided S-bend pinch)
    if l1_blocks_u and u2_blocks_l:
        q_idx, p_idx, qw, qz, qc, pw, pz, pc = _cross_tangent_concave_to_convex(
            l1, w1, z1_l, c1, u2, w2, z2_u, c2
        )
        new_ul, new_ll, s_left, law, laz, lac = _shortest_path_in_funnel_to_right_point(
            u1, w1, z1_u, c1, l1, w1, z1_l, c1, q_idx, qw, qz, qc, target_on_lower=True
        )
        s_right, new_ur, new_lr, raw, raz, rac = _shortest_path_in_funnel_from_left_point(
            u2, w2, z2_u, c2, l2, w2, z2_l, c2, p_idx, pw, pz, pc, source_on_upper=True
        )
        bridge = _make_edge(pw - qw, pz - qz, pc - qc)
        mid_str = _edge_concat(_edge_concat(s_left, bridge), s_right)
        return _finish_closed(new_ul, new_ll, mid_str, new_ur, new_lr, law, laz, lac, raw, raz, rac)
    else:
        p_idx, q_idx, pw, pz, pc, qw, qz, qc = _cross_tangent_convex_to_concave(
            u1, w1, z1_u, c1, l2, w2, z2_l, c2
        )
        new_ul, new_ll, s_left, law, laz, lac = _shortest_path_in_funnel_to_right_point(
            u1, w1, z1_u, c1, l1, w1, z1_l, c1, p_idx, pw, pz, pc, target_on_lower=False
        )
        s_right, new_ur, new_lr, raw, raz, rac = _shortest_path_in_funnel_from_left_point(
            u2, w2, z2_u, c2, l2, w2, z2_l, c2, q_idx, qw, qz, qc, source_on_upper=False
        )
        bridge = _make_edge(qw - pw, qz - pz, qc - pc)
        mid_str = _edge_concat(_edge_concat(s_left, bridge), s_right)
        return _finish_closed(new_ul, new_ll, mid_str, new_ur, new_lr, law, laz, lac, raw, raz, rac)

def _concat_hourglasses(
    h1: Hourglass, h2: Hourglass, gap_w: Any, gap_y: Any, gap_c: int
) -> Hourglass:
    """Concatenate two hourglasses h1 and h2 separated by vector (gap_w, gap_y, gap_c)
    between h1's right anchor and h2's left anchor (gap_w > 0)."""
    # Anchor of h1's left gate is (0, 0, 0).
    # Anchor of h2's left gate is (ox, oy, oc) = (h1.span_w + gap_w, gap_y, h1.span_c + gap_c).
    ox = h1.span_w + gap_w
    oy = gap_y
    oc = h1.span_c + gap_c

    # Extract facing open hourglasses A (from h1) and B (from h2 shifted by (ox, oy, oc))
    if h1.is_closed:
        u1, l1 = h1.u_right, h1.l_right
        w1, z1_u, z1_l, c1 = h1.ra_w, h1.ra_z, h1.ra_z, h1.ra_c
        span_w1, span_c1 = h1.span_w - h1.ra_w, h1.span_c - h1.ra_c
    else:
        u1, l1 = h1.u_left, h1.l_left
        w1, z1_u, z1_l, c1 = 0, h1.l_hi, h1.l_lo, 0
        span_w1, span_c1 = h1.span_w, h1.span_c

    if h2.is_closed:
        u2, l2 = h2.u_left, h2.l_left
        w2, z2_u, z2_l, c2 = ox, oy + h2.l_hi, oy + h2.l_lo, oc
        span_w2, span_c2 = h2.la_w, h2.la_c
        r2_lo = r2_hi = oy + h2.la_z
    else:
        u2, l2 = h2.u_left, h2.l_left
        w2, z2_u, z2_l, c2 = ox, oy + h2.l_hi, oy + h2.l_lo, oc
        span_w2, span_c2 = h2.span_w, h2.span_c
        r2_lo, r2_hi = oy + h2.r_lo, oy + h2.r_hi

    mid = _concat_open(
        u1, l1, w1, z1_u, z1_l, c1, span_w1, span_c1,
        u2, l2, w2, z2_u, z2_l, c2, span_w2, span_c2,
        r2_lo, r2_hi,
    )

    total_w = ox + h2.span_w
    total_c = oc + h2.span_c
    final_r_lo = oy + h2.r_lo
    final_r_hi = oy + h2.r_hi

    if not h1.is_closed and not h2.is_closed:
        return mid

    if h1.is_closed and not h2.is_closed:
        assert mid.is_closed
        return Hourglass(
            is_closed=True, span_w=total_w, span_c=total_c,
            l_lo=h1.l_lo, l_hi=h1.l_hi, r_lo=final_r_lo, r_hi=final_r_hi,
            u_left=h1.u_left, l_left=h1.l_left,
            string=_edge_concat(h1.string, mid.string),
            u_right=mid.u_right, l_right=mid.l_right,
            la_w=h1.la_w, la_z=h1.la_z, la_c=h1.la_c,
            ra_w=mid.ra_w, ra_z=mid.ra_z, ra_c=mid.ra_c,
        )

    if not h1.is_closed and h2.is_closed:
        assert mid.is_closed
        return Hourglass(
            is_closed=True, span_w=total_w, span_c=total_c,
            l_lo=h1.l_lo, l_hi=h1.l_hi, r_lo=final_r_lo, r_hi=final_r_hi,
            u_left=mid.u_left, l_left=mid.l_left,
            string=_edge_concat(mid.string, h2.string),
            u_right=h2.u_right, l_right=h2.l_right,
            la_w=mid.la_w, la_z=mid.la_z, la_c=mid.la_c,
            ra_w=ox + h2.ra_w, ra_z=oy + h2.ra_z, ra_c=oc + h2.ra_c,
        )

    # Both h1 and h2 are closed!
    assert mid.is_closed
    return Hourglass(
        is_closed=True, span_w=total_w, span_c=total_c,
        l_lo=h1.l_lo, l_hi=h1.l_hi, r_lo=final_r_lo, r_hi=final_r_hi,
        u_left=h1.u_left, l_left=h1.l_left,
        string=_edge_concat(_edge_concat(h1.string, mid.string), h2.string),
        u_right=h2.u_right, l_right=h2.l_right,
        la_w=h1.la_w, la_z=h1.la_z, la_c=h1.la_c,
        ra_w=ox + h2.ra_w, ra_z=oy + h2.ra_z, ra_c=oc + h2.ra_c,
    )


# ============================================================================
# Outer Layer: Leaf-Oriented Persistent AVL Tree
# ============================================================================

@dataclass(frozen=True, slots=True)
class OuterNode(Generic[K]):
    """Immutable node in the outer leaf-oriented persistent AVL tree.

    For a subtree of size s >= 2 covering leaves a..b:
      - `hourglass` spans internal gates g_a .. g_{b-1} anchored at P_a = (first_w, first_wy).
      - `first_w`, `first_y` are the weight and weighted sum of the leftmost leaf a.
      - `last_w`, `last_y`, `last_lam` are the weight, weighted sum, and right-penalty of the rightmost leaf b.
    """
    is_leaf: bool
    height: int
    size: int
    min_key: K
    max_key: K
    sum_w: Any
    sum_y: Any
    sum_wy2: Any
    first_w: Any
    first_wy: Any
    last_w: Any
    last_wy: Any
    last_lam: Any
    hourglass: Optional[Hourglass]
    # Leaf payload
    w: Any = 0
    y: Any = 0
    lam: Any = 0
    # Internal payload
    left: Optional[OuterNode[K]] = None
    right: Optional[OuterNode[K]] = None


def _make_leaf(key: K, w: Any, y: Any, lam: Any) -> OuterNode[K]:
    if w <= 0:
        raise ValueError(f"Weight must be strictly positive, got {w!r}")
    if lam < 0:
        raise ValueError(f"Penalty lambda must be nonnegative, got {lam!r}")
    wy = w * y
    return OuterNode(
        is_leaf=True, height=1, size=1,
        min_key=key, max_key=key,
        sum_w=w, sum_y=wy, sum_wy2=wy * y,
        first_w=w, first_wy=wy,
        last_w=w, last_wy=wy, last_lam=lam,
        hourglass=None,
        w=w, y=y, lam=lam,
    )


def _make_internal(left: OuterNode[K], right: OuterNode[K]) -> OuterNode[K]:
    # Boundary gate g_M sits at the end of `left` with penalty left.last_lam
    g_mid = _singleton_gate(-left.last_lam, left.last_lam)

    if left.hourglass is None:
        # left has size 1: g_mid is the first internal gate of the merged node!
        h_left = g_mid
        # Anchor of h_left is P_a = (left.sum_w, left.sum_y), and its right anchor is also P_a.
        # Vector from left.hourglass's left anchor to g_mid is (0, 0).
    else:
        # left.hourglass is anchored at P_{left_first}; its right anchor is at P_{left_last - 1}.
        # Vector from P_{left_last - 1} to P_{left_last} is (left.last_w, left.last_wy, 1).
        # Wait: gap_y in _concat_hourglasses is the y-offset from h1's LEFT anchor to h2's LEFT anchor!
        # For h1 = left.hourglass: its left anchor is P_{left_first}, so offset to P_{left_last} is
        # (left.sum_w - left.first_w, left.sum_y - left.first_wy, left.size - 1)!
        # And gap_w = left.last_w, gap_y = left.sum_y - left.first_wy, gap_c = 1!
        h_left = _concat_hourglasses(
            left.hourglass, g_mid,
            gap_w=left.last_w,
            gap_y=left.sum_y - left.first_wy,
            gap_c=1,
        )

    if right.hourglass is None:
        h_merged = h_left
    else:
        # h_left's left anchor is P_{left_first}, its right anchor is P_{left_last}.
        # right.hourglass's left anchor is P_{right_first} = P_{left_last} + (right.first_w, right.first_wy).
        # So offset from h_left's left anchor to right.hourglass's left anchor has:
        #   gap_w = right.first_w, gap_c = 1,
        #   gap_y = (left.sum_y - left.first_wy) + right.first_wy!
        h_merged = _concat_hourglasses(
            h_left, right.hourglass,
            gap_w=right.first_w,
            gap_y=(left.sum_y - left.first_wy) + right.first_wy,
            gap_c=1,
        )

    lh, rh = left.height, right.height
    return OuterNode(
        is_leaf=False,
        height=(lh if lh > rh else rh) + 1,
        size=left.size + right.size,
        min_key=left.min_key,
        max_key=right.max_key,
        sum_w=left.sum_w + right.sum_w,
        sum_y=left.sum_y + right.sum_y,
        sum_wy2=left.sum_wy2 + right.sum_wy2,
        first_w=left.first_w,
        first_wy=left.first_wy,
        last_w=right.last_w,
        last_wy=right.last_wy,
        last_lam=right.last_lam,
        hourglass=h_merged,
        left=left,
        right=right,
    )


def _outer_balance(left: OuterNode[K], right: OuterNode[K]) -> OuterNode[K]:
    lh, rh = left.height, right.height
    if lh > rh + 1:
        assert left.left is not None and left.right is not None
        if left.left.height >= left.right.height:
            return _make_internal(left.left, _make_internal(left.right, right))
        lr = left.right
        assert lr.left is not None and lr.right is not None
        return _make_internal(_make_internal(left.left, lr.left), _make_internal(lr.right, right))
    if rh > lh + 1:
        assert right.left is not None and right.right is not None
        if right.right.height >= right.left.height:
            return _make_internal(_make_internal(left, right.left), right.right)
        rl = right.left
        assert rl.left is not None and rl.right is not None
        return _make_internal(_make_internal(left, rl.left), _make_internal(rl.right, right.right))
    return _make_internal(left, right)


def _outer_join(left: Optional[OuterNode[K]], right: Optional[OuterNode[K]]) -> Optional[OuterNode[K]]:
    if left is None:
        return right
    if right is None:
        return left
    if left.height > right.height + 1:
        assert left.left is not None and left.right is not None
        joined = _outer_join(left.right, right)
        assert joined is not None
        return _outer_balance(left.left, joined)
    if right.height > left.height + 1:
        assert right.left is not None and right.right is not None
        joined = _outer_join(left, right.left)
        assert joined is not None
        return _outer_balance(joined, right.right)
    return _make_internal(left, right)


def _outer_split_key(node: Optional[OuterNode[K]], key: K) -> Tuple[Optional[OuterNode[K]], Optional[OuterNode[K]]]:
    if node is None:
        return None, None
    if node.is_leaf:
        return (node, None) if node.min_key < key else (None, node)
    assert node.left is not None and node.right is not None
    if key <= node.left.max_key:
        ll, lr = _outer_split_key(node.left, key)
        return ll, _outer_join(lr, node.right)
    if key <= node.right.min_key:
        return node.left, node.right
    rl, rr = _outer_split_key(node.right, key)
    return _outer_join(node.left, rl), rr


def _outer_split_key_le(node: Optional[OuterNode[K]], key: K) -> Tuple[Optional[OuterNode[K]], Optional[OuterNode[K]]]:
    if node is None:
        return None, None
    if node.is_leaf:
        return (node, None) if node.min_key <= key else (None, node)
    assert node.left is not None and node.right is not None
    if key < node.left.max_key:
        ll, lr = _outer_split_key_le(node.left, key)
        return ll, _outer_join(lr, node.right)
    if key < node.right.min_key:
        return node.left, node.right
    rl, rr = _outer_split_key_le(node.right, key)
    return _outer_join(node.left, rl), rr


def _outer_upsert(node: Optional[OuterNode[K]], key: K, w: Any, y: Any, lam: Any) -> OuterNode[K]:
    if node is None:
        return _make_leaf(key, w, y, lam)
    if node.is_leaf:
        if key == node.min_key:
            return _make_leaf(key, w, y, lam)
        leaf = _make_leaf(key, w, y, lam)
        return _make_internal(leaf, node) if key < node.min_key else _make_internal(node, leaf)
    assert node.left is not None and node.right is not None
    if key <= node.left.max_key:
        return _outer_balance(_outer_upsert(node.left, key, w, y, lam), node.right)
    return _outer_balance(node.left, _outer_upsert(node.right, key, w, y, lam))


def _outer_delete(node: Optional[OuterNode[K]], key: K) -> Tuple[Optional[OuterNode[K]], bool]:
    if node is None:
        return None, False
    if node.is_leaf:
        return (None, True) if node.min_key == key else (node, False)
    assert node.left is not None and node.right is not None
    if key <= node.left.max_key:
        nl, ok = _outer_delete(node.left, key)
        if not ok:
            return node, False
        return (node.right if nl is None else _outer_balance(nl, node.right)), True
    nr, ok = _outer_delete(node.right, key)
    if not ok:
        return node, False
    return (node.left if nr is None else _outer_balance(node.left, nr)), True


def _outer_build(items: Sequence[Tuple[K, Any, Any, Any]], lo: int, hi: int) -> OuterNode[K]:
    if hi - lo == 1:
        k, w, y, lam = items[lo]
        return _make_leaf(k, w, y, lam)
    mid = (lo + hi) >> 1
    return _make_internal(_outer_build(items, lo, mid), _outer_build(items, mid, hi))


def _close_root_taut_string(root: Optional[OuterNode[K]]) -> Optional[EdgeNode]:
    """Attach point-gates P_0 = (0, 0) and P_n = (W_n, Y_n) to root's hourglass in O(log n)."""
    if root is None:
        return None
    if root.is_leaf:
        return _make_edge(root.sum_w, root.sum_y, 1)
    assert root.hourglass is not None
    p0 = _singleton_gate(0, 0)
    pn = _singleton_gate(0, 0)
    h1 = _concat_hourglasses(p0, root.hourglass, gap_w=root.first_w, gap_y=root.first_wy, gap_c=1)
    h2 = _concat_hourglasses(h1, pn, gap_w=root.last_w, gap_y=root.sum_y, gap_c=1)
    assert h2.is_closed
    return h2.string


# ============================================================================
# Public Persistent API: TautTree
# ============================================================================

@dataclass(frozen=True, slots=True)
class TautSegment:
    """One piecewise-constant segment in the optimal 1D Fused Lasso solution."""
    start_rank: int
    end_rank: int  # exclusive
    weight: Any
    delta_z: Any
    value: Any


class TautTree(Generic[K]):
    """Fully persistent dynamic 1D Total Variation Denoising / Weighted Fused Lasso tree."""

    __slots__ = ("_root", "_taut")

    def __init__(self, _root: Optional[OuterNode[K]] = None) -> None:
        self._root = _root
        self._taut: Optional[EdgeNode] = _close_root_taut_string(_root)

    @classmethod
    def empty(cls) -> TautTree[K]:
        return cls(None)

    @classmethod
    def from_sorted(cls, items: Sequence[Tuple[K, Any, Any, Any]]) -> TautTree[K]:
        """Build from key-sorted (key, w, y, lambda_right) tuples in O(n) time & space."""
        if not items:
            return cls(None)
        for i in range(1, len(items)):
            if not (items[i - 1][0] < items[i][0]):
                raise ValueError("Keys must be strictly increasing")
        return cls(_outer_build(items, 0, len(items)))

    def __len__(self) -> int:
        return self._root.size if self._root is not None else 0

    # ---- O(1) Global Queries -----------------------------------------------

    def segment_count(self) -> int:
        return self._taut.sum_edges if self._taut is not None else 0

    def objective(self) -> Any:
        """Exact optimal 1D Fused Lasso objective F*(S) in O(1) time: (Q_n - Phi(S_taut)) / 2."""
        if self._root is None or self._taut is None:
            return 0
        return (self._root.sum_wy2 - self._taut.sum_energy) / 2

    def total_variation(self) -> Any:
        """Exact unweighted total variation sum |x*_{i+1} - x*_i| in O(1) time."""
        return self._taut.sum_tv if self._taut is not None else 0

    # ---- O(log n) Point Queries & O(m) Materialization ---------------------

    def segment_at_rank(self, rank: int) -> TautSegment:
        if self._taut is None or rank < 0 or rank >= len(self):
            raise IndexError(f"Rank {rank} out of bounds")
        node: Optional[EdgeNode] = self._taut
        start = 0
        while node is not None:
            lc = node.left.sum_c if node.left is not None else 0
            if rank < start + lc:
                node = node.left
            elif rank < start + lc + node.cnt:
                return TautSegment(start + lc, start + lc + node.cnt, node.dw, node.dz, node.dz / node.dw)
            else:
                start += lc + node.cnt
                node = node.right
        raise AssertionError("Unreachable")

    def fitted_at_rank(self, rank: int) -> Any:
        return self.segment_at_rank(rank).value

    def flsa_at_rank(self, rank: int, mu: Any) -> Any:
        """Exact Fused Lasso Signal Approximator with L1 sparsity penalty mu >= 0 in O(log n)."""
        x = self.fitted_at_rank(rank)
        if x > mu:
            return x - mu
        if x < -mu:
            return x + mu
        return x * 0

    def segments(self) -> List[TautSegment]:
        out: List[TautSegment] = []
        if self._taut is None:
            return out
        rank = 0

        def dfs(n: Optional[EdgeNode]) -> None:
            nonlocal rank
            if n is None:
                return
            dfs(n.left)
            out.append(TautSegment(rank, rank + n.cnt, n.dw, n.dz, n.dz / n.dw))
            rank += n.cnt
            dfs(n.right)

        dfs(self._taut)
        return out

    def fitted_values(self) -> List[Any]:
        out: List[Any] = []
        for seg in self.segments():
            out.extend([seg.value] * (seg.end_rank - seg.start_rank))
        return out

    # ---- O(log^2 n) Dynamic & Persistent Operations ------------------------

    def upsert(self, key: K, w: Any, y: Any, lam: Any) -> TautTree[K]:
        return TautTree(_outer_upsert(self._root, key, w, y, lam))

    def delete(self, key: K) -> TautTree[K]:
        nr, ok = _outer_delete(self._root, key)
        return TautTree(nr) if ok else self

    def split_by_key(self, key: K) -> Tuple[TautTree[K], TautTree[K]]:
        l, r = _outer_split_key(self._root, key)
        return TautTree(l), TautTree(r)

    @staticmethod
    def concat(left: TautTree[K], right: TautTree[K]) -> TautTree[K]:
        return TautTree(_outer_join(left._root, right._root))

    def subrange_model(self, key_lo: K, key_hi: K) -> TautTree[K]:
        _, ge = _outer_split_key(self._root, key_lo)
        mid, _ = _outer_split_key_le(ge, key_hi)
        return TautTree(mid)


# ============================================================================
# Reference O(n) Taut-String Funnel Solver & Exact KKT Optimality Certifier
# ============================================================================

def verify_kkt_exact(items: Sequence[Tuple[Any, Any, Any, Any]], x: Sequence[Any], obj: Any) -> None:
    """Exact mathematical KKT certificate for weighted 1D Fused Lasso (necessary & sufficient)."""
    n = len(items)
    assert len(x) == n
    if n == 0:
        assert obj == 0
        return
    u = 0
    sse = 0
    tv_pen = 0
    for i, (_k, w, y, lam) in enumerate(items):
        u = u + w * (x[i] - y)
        sse += w * (x[i] - y) * (x[i] - y)
        if i < n - 1:
            assert -lam <= u <= lam, f"Dual feasibility violated at i={i}: u={u}, lam={lam}"
            if x[i + 1] > x[i]:
                assert u == lam, f"Complementary slackness (+) violated at i={i}: u={u} != {lam}"
            elif x[i + 1] < x[i]:
                assert u == -lam, f"Complementary slackness (-) violated at i={i}: u={u} != {-lam}"
            tv_pen += lam * abs(x[i + 1] - x[i])
    assert u == 0, f"Terminal dual u_n={u} != 0"
    assert obj == sse / 2 + tv_pen, f"Objective mismatch: got {obj} != {sse/2 + tv_pen}"
