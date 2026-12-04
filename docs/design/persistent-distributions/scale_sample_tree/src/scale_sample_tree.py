"""
ScaleSampleTree: Persistent Key-Ordered Weighted Sampling Tree with Lazy
Multiplicative Range Scaling and Optimal Binomial/Poisson Split Sampling.

Zero external dependencies (Python 3.10+ standard library only).
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Generic, Iterator, List, Optional, Tuple, TypeVar

K = TypeVar("K")
V = TypeVar("V")


# ============================================================================
# Exact O(1)-expected-time Binomial and Poisson samplers (pure Python)
# ============================================================================

def sample_binomial(n: int, p: float, rng: random.Random) -> int:
    """
    Exact O(1)-expected-time Binomial(n, p) sampler independent of n.
    Uses:
      - Direct inversion (BDRV) when n * min(p, 1-p) < 10.
      - Kachitvichyanukul & Schmeiser (1988) BTPE rejection algorithm when
        n * min(p, 1-p) >= 10.
    """
    if n <= 0 or p <= 0.0:
        return 0
    if p >= 1.0:
        return n

    flipped = False
    if p > 0.5:
        p = 1.0 - p
        flipped = True

    q = 1.0 - p
    np_val = n * p

    if np_val < 10.0:
        # Exact inversion from k = 0
        # Handle tiny p carefully to avoid underflow on q**n
        if n <= 1000 or np_val < 1e-6:
            # Exact log-space start
            log_p0 = n * math.log1p(-p)
            p_k = math.exp(log_p0)
        else:
            p_k = math.exp(n * math.log1p(-p))
        u = rng.random()
        ratio = p / q
        k = 0
        while u > p_k and k < n:
            u -= p_k
            k += 1
            p_k *= ((n - k + 1) / k) * ratio
            if p_k == 0.0:
                break
        return (n - k) if flipped else k

    # BTPE algorithm (Kachitvichyanukul & Schmeiser 1988, CACM 31(2):216-222)
    fm = np_val + p
    m = int(fm)
    p1 = math.floor(2.195 * math.sqrt(np_val * q) - 4.6 * q) + 0.5
    xm = m + 0.5
    xl = xm - p1
    xr = xm + p1
    c = 0.134 + 20.5 / (15.3 + m)
    a = (fm - xl) / (fm - xl * p)
    laml = a * (1.0 + 0.5 * a)
    a = (xr - fm) / (xr * q)
    lamr = a * (1.0 + 0.5 * a)
    p2 = p1 * (1.0 + 2.0 * c)
    p3 = p2 + c / laml
    p4 = p3 + c / lamr

    r = p / q
    nr = (n + 1) * r
    log_r = math.log(r)
    lgamma_m1 = math.lgamma(m + 1)
    lgamma_nm1 = math.lgamma(n - m + 1)

    while True:
        u = rng.random() * p4
        v = rng.random()
        if u <= p1:
            y = int(math.floor(xm - p1 * v + u))
            return (n - y) if flipped else y
        elif u <= p2:
            x = xl + (u - p1) / c
            v = v * c + 1.0 - abs(m - x + 0.5) / p1
            if v > 1.0 or v <= 0.0:
                continue
            y = int(math.floor(x))
        elif u <= p3:
            if v <= 0.0:
                continue
            y = int(math.floor(xl + math.log(v) / laml))
            if y < 0:
                continue
            v = v * (u - p2) * laml
        else:
            if v <= 0.0:
                continue
            y = int(math.floor(xr - math.log(v) / lamr))
            if y > n:
                continue
            v = v * (u - p3) * lamr

        # Acceptance / rejection step
        k = abs(y - m)
        if k <= 20 or k >= 0.5 * np_val * q - 1.0:
            # Direct recursive probability ratio
            f = 1.0
            if m < y:
                for i in range(m + 1, y + 1):
                    f *= (nr / i - r)
            elif m > y:
                for i in range(y + 1, m + 1):
                    f /= (nr / i - r)
            if v <= f:
                return (n - y) if flipped else y
        else:
            # Log-gamma exact acceptance test (exact, avoids Stirling approx drift)
            log_f = (
                lgamma_m1 + lgamma_nm1
                - math.lgamma(y + 1) - math.lgamma(n - y + 1)
                + (y - m) * log_r
            )
            if v <= 0.0 or math.log(v) <= log_f:
                return (n - y) if flipped else y


def sample_poisson(lam: float, rng: random.Random) -> int:
    """
    Exact O(1)-expected-time Poisson(lam) sampler independent of lam.
    Uses:
      - Knuth's product method for lam < 30.
      - Atkinson (1979) PA rejection method for lam >= 30.
    """
    if lam <= 0.0:
        return 0
    if lam < 30.0:
        L = math.exp(-lam)
        k = 0
        p = 1.0
        while True:
            k += 1
            p *= rng.random()
            if p <= L:
                return k - 1

    # Atkinson (1979) exact PA method
    c = 0.767 - 3.36 / lam
    beta = math.pi / math.sqrt(3.0 * lam)
    alpha = beta * lam
    k_const = math.log(c) - lam - math.log(beta)
    log_lam = math.log(lam)

    while True:
        u = rng.random()
        if u <= 0.0 or u >= 1.0:
            continue
        x = (alpha - math.log((1.0 - u) / u)) / beta
        n = int(math.floor(x + 0.5))
        if n < 0:
            continue
        v = rng.random()
        if v <= 0.0:
            continue
        y = alpha - beta * x
        lhs = y + math.log(v / ((1.0 + math.exp(y)) ** 2))
        rhs = k_const + n * log_lam - math.lgamma(n + 1)
        if lhs <= rhs:
            return n


# ============================================================================
# Immutable AVL Node with Lazy Multiplicative Weight Scaling
# ============================================================================

@dataclass(frozen=True, slots=True)
class _Node(Generic[K, V]):
    key: K
    weight: float        # own raw weight (before this node's scale tag)
    value: V
    left: Optional[_Node[K, V]]
    right: Optional[_Node[K, V]]
    height: int
    size: int
    total_weight: float  # effective subtree weight (INCLUDING this node's scale)
    scale: float         # lazy multiplicative factor applied to self & descendants


def _h(node: Optional[_Node[K, V]]) -> int:
    return 0 if node is None else node.height


def _sz(node: Optional[_Node[K, V]]) -> int:
    return 0 if node is None else node.size


def _wt(node: Optional[_Node[K, V]]) -> float:
    return 0.0 if node is None else node.total_weight


def _make(
    key: K,
    weight: float,
    value: V,
    left: Optional[_Node[K, V]],
    right: Optional[_Node[K, V]],
    scale: float = 1.0,
) -> _Node[K, V]:
    hl = _h(left)
    hr = _h(right)
    raw_total = weight + _wt(left) + _wt(right)
    return _Node(
        key=key,
        weight=weight,
        value=value,
        left=left,
        right=right,
        height=(hl if hl > hr else hr) + 1,
        size=1 + _sz(left) + _sz(right),
        total_weight=raw_total * scale,
        scale=scale,
    )


def _apply_scale(node: Optional[_Node[K, V]], factor: float) -> Optional[_Node[K, V]]:
    """O(1) persistent lazy multiplicative scaling on a subtree."""
    if node is None or factor == 1.0:
        return node
    new_scale = node.scale * factor
    return _Node(
        key=node.key,
        weight=node.weight,
        value=node.value,
        left=node.left,
        right=node.right,
        height=node.height,
        size=node.size,
        total_weight=node.total_weight * factor,
        scale=new_scale,
    )


def _push(node: _Node[K, V]) -> Tuple[float, Optional[_Node[K, V]], Optional[_Node[K, V]]]:
    """Push node's lazy scale one level down; O(1)."""
    s = node.scale
    if s == 1.0:
        return node.weight, node.left, node.right
    return (
        node.weight * s,
        _apply_scale(node.left, s),
        _apply_scale(node.right, s),
    )


# ============================================================================
# Persistent Join-Based AVL Primitives (Blelloch, Ferizovic & Sun 2016)
# ============================================================================

def _rot_right(y: _Node[K, V]) -> _Node[K, V]:
    yw, yl, yr = _push(y)
    assert yl is not None
    xw, xl, xr = _push(yl)
    new_y = _make(y.key, yw, y.value, xr, yr, 1.0)
    return _make(yl.key, xw, yl.value, xl, new_y, 1.0)


def _rot_left(x: _Node[K, V]) -> _Node[K, V]:
    xw, xl, xr = _push(x)
    assert xr is not None
    yw, yl, yr = _push(xr)
    new_x = _make(x.key, xw, x.value, xl, yl, 1.0)
    return _make(xr.key, yw, xr.value, new_x, yr, 1.0)


def _balance(
    key: K,
    weight: float,
    value: V,
    left: Optional[_Node[K, V]],
    right: Optional[_Node[K, V]],
) -> _Node[K, V]:
    hl = _h(left)
    hr = _h(right)
    if hl > hr + 1:
        assert left is not None
        lw, ll, lr = _push(left)
        if _h(ll) >= _h(lr):
            return _make(left.key, lw, left.value, ll, _make(key, weight, value, lr, right, 1.0), 1.0)
        else:
            assert lr is not None
            lrw, lrl, lrr = _push(lr)
            new_l = _make(left.key, lw, left.value, ll, lrl, 1.0)
            new_r = _make(key, weight, value, lrr, right, 1.0)
            return _make(lr.key, lrw, lr.value, new_l, new_r, 1.0)
    elif hr > hl + 1:
        assert right is not None
        rw, rl, rr = _push(right)
        if _h(rr) >= _h(rl):
            return _make(right.key, rw, right.value, _make(key, weight, value, left, rl, 1.0), rr, 1.0)
        else:
            assert rl is not None
            rlw, rll, rlr = _push(rl)
            new_l = _make(key, weight, value, left, rll, 1.0)
            new_r = _make(right.key, rw, right.value, rlr, rr, 1.0)
            return _make(rl.key, rlw, rl.value, new_l, new_r, 1.0)
    return _make(key, weight, value, left, right, 1.0)


def _join_right(
    tl: _Node[K, V], k: K, w: float, v: V, tr: Optional[_Node[K, V]]
) -> _Node[K, V]:
    lw, ll, lr = _push(tl)
    if _h(lr) <= _h(tr) + 1:
        t_new = _make(k, w, v, lr, tr, 1.0)
        if _h(t_new) <= _h(ll) + 1:
            return _make(tl.key, lw, tl.value, ll, t_new, 1.0)
        return _balance(tl.key, lw, tl.value, ll, _rot_right(t_new))
    assert lr is not None
    t_new = _join_right(lr, k, w, v, tr)
    return _balance(tl.key, lw, tl.value, ll, t_new)


def _join_left(
    tl: Optional[_Node[K, V]], k: K, w: float, v: V, tr: _Node[K, V]
) -> _Node[K, V]:
    rw, rl, rr = _push(tr)
    if _h(rl) <= _h(tl) + 1:
        t_new = _make(k, w, v, tl, rl, 1.0)
        if _h(t_new) <= _h(rr) + 1:
            return _make(tr.key, rw, tr.value, t_new, rr, 1.0)
        return _balance(tr.key, rw, tr.value, _rot_left(t_new), rr)
    assert rl is not None
    t_new = _join_left(tl, k, w, v, rl)
    return _balance(tr.key, rw, tr.value, t_new, rr)


def _join_pivot(
    tl: Optional[_Node[K, V]], k: K, w: float, v: V, tr: Optional[_Node[K, V]]
) -> _Node[K, V]:
    hl = _h(tl)
    hr = _h(tr)
    if hl > hr + 1:
        assert tl is not None
        return _join_right(tl, k, w, v, tr)
    if hr > hl + 1:
        assert tr is not None
        return _join_left(tl, k, w, v, tr)
    return _make(k, w, v, tl, tr, 1.0)


def _pop_max(node: _Node[K, V]) -> Tuple[K, float, V, Optional[_Node[K, V]]]:
    w, l, r = _push(node)
    if r is None:
        return node.key, w, node.value, l
    mk, mw, mv, new_r = _pop_max(r)
    return mk, mw, mv, _balance(node.key, w, node.value, l, new_r)


def _join_disjoint(
    tl: Optional[_Node[K, V]], tr: Optional[_Node[K, V]]
) -> Optional[_Node[K, V]]:
    if tl is None:
        return tr
    if tr is None:
        return tl
    mk, mw, mv, new_tl = _pop_max(tl)
    return _join_pivot(new_tl, mk, mw, mv, tr)


def _split(
    node: Optional[_Node[K, V]], key: K
) -> Tuple[Optional[_Node[K, V]], Optional[Tuple[K, float, V]], Optional[_Node[K, V]]]:
    if node is None:
        return None, None, None
    w, l, r = _push(node)
    if key == node.key:
        return l, (node.key, w, node.value), r
    if key < node.key:
        ll, mid, lr = _split(l, key)
        return ll, mid, _join_pivot(lr, node.key, w, node.value, r)
    else:
        rl, mid, rr = _split(r, key)
        return _join_pivot(l, node.key, w, node.value, rl), mid, rr


# ============================================================================
# Point Updates
# ============================================================================

def _upsert(
    node: Optional[_Node[K, V]], key: K, weight: float, value: V
) -> _Node[K, V]:
    if node is None:
        return _make(key, weight, value, None, None, 1.0)
    w, l, r = _push(node)
    if key == node.key:
        return _make(key, weight, value, l, r, 1.0)
    if key < node.key:
        return _balance(node.key, w, node.value, _upsert(l, key, weight, value), r)
    else:
        return _balance(node.key, w, node.value, l, _upsert(r, key, weight, value))


def _delete(node: Optional[_Node[K, V]], key: K) -> Optional[_Node[K, V]]:
    if node is None:
        return None
    w, l, r = _push(node)
    if key == node.key:
        return _join_disjoint(l, r)
    if key < node.key:
        new_l = _delete(l, key)
        if new_l is l and node.scale == 1.0:
            return node
        return _balance(node.key, w, node.value, new_l, r)
    else:
        new_r = _delete(r, key)
        if new_r is r and node.scale == 1.0:
            return node
        return _balance(node.key, w, node.value, l, new_r)


# ============================================================================
# Zero-Allocation Read Queries & Sampling
# ============================================================================

def _lookup(node: Optional[_Node[K, V]], key: K) -> Optional[Tuple[float, V]]:
    acc = 1.0
    cur = node
    while cur is not None:
        acc *= cur.scale
        if key == cur.key:
            return cur.weight * acc, cur.value
        cur = cur.left if key < cur.key else cur.right
    return None


def _range_weight(
    node: Optional[_Node[K, V]],
    k_lo: K,
    k_hi: K,
    acc: float,
    lo_unbounded: bool = False,
    hi_unbounded: bool = False,
) -> float:
    if node is None or node.total_weight == 0.0:
        return 0.0
    if lo_unbounded and hi_unbounded:
        return node.total_weight * acc
    eff_acc = acc * node.scale
    if not lo_unbounded and node.key < k_lo:
        return _range_weight(node.right, k_lo, k_hi, eff_acc, False, hi_unbounded)
    if not hi_unbounded and node.key > k_hi:
        return _range_weight(node.left, k_lo, k_hi, eff_acc, lo_unbounded, False)
    total = node.weight * eff_acc
    total += _range_weight(node.left, k_lo, k_hi, eff_acc, lo_unbounded, True)
    total += _range_weight(node.right, k_lo, k_hi, eff_acc, True, hi_unbounded)
    return total


def _sample_one_from_node(
    node: _Node[K, V], acc: float, rng: random.Random
) -> Tuple[K, float, V]:
    """Zero-allocation O(log n) single weighted draw from a non-zero subtree."""
    target = rng.random() * (node.total_weight * acc)
    cur = node
    cur_acc = acc
    while True:
        cur_acc *= cur.scale
        lw = _wt(cur.left) * cur_acc
        if cur.left is not None and target < lw:
            cur = cur.left
            continue
        target -= lw
        sw = cur.weight * cur_acc
        if target < sw or cur.right is None or _wt(cur.right) == 0.0:
            return cur.key, sw, cur.value
        target -= sw
        cur = cur.right


def _sample_batch_node(
    node: Optional[_Node[K, V]],
    m: int,
    acc: float,
    rng: random.Random,
    out: List[Tuple[K, int, float, V]],
) -> None:
    """
    Exact Binomial-Split batch sampling with replacement from `node`.
    Appends (key, count, eff_weight, value) for every key with count > 0,
    in ascending key order. Zero tree allocations.
    """
    if m <= 0 or node is None or node.total_weight <= 0.0:
        return
    eff_acc = acc * node.scale
    total_w = node.total_weight * acc
    if total_w <= 0.0:
        return

    lw = _wt(node.left) * eff_acc
    sw = node.weight * eff_acc
    rw = _wt(node.right) * eff_acc
    denom = lw + sw + rw
    if denom <= 0.0:
        return

    if lw > 0.0:
        p_l = lw / denom
        m_l = sample_binomial(m, p_l, rng)
    else:
        m_l = 0
    rem = m - m_l

    rem_w = sw + rw
    if rem > 0 and sw > 0.0:
        if rw <= 0.0:
            m_self = rem
        else:
            m_self = sample_binomial(rem, sw / rem_w, rng)
    else:
        m_self = 0
    m_r = rem - m_self

    if m_l > 0:
        _sample_batch_node(node.left, m_l, eff_acc, rng, out)
    if m_self > 0:
        out.append((node.key, m_self, sw, node.value))
    if m_r > 0:
        _sample_batch_node(node.right, m_r, eff_acc, rng, out)


def _collect_range_pieces(
    node: Optional[_Node[K, V]],
    k_lo: K,
    k_hi: K,
    acc: float,
    lo_unbounded: bool,
    hi_unbounded: bool,
    pieces: List[Tuple[bool, _Node[K, V], float, float]],
) -> None:
    """
    Collects O(log n) disjoint canonical pieces covering [k_lo, k_hi] in key order.
    Each piece is (is_subtree, node, piece_eff_weight, acc_for_piece):
      - If is_subtree=True: whole subtree `node` with parent acc `acc`
      - If is_subtree=False: single node `node` with effective scale `eff_acc`
    Zero tree node allocations!
    """
    if node is None or node.total_weight <= 0.0:
        return
    if lo_unbounded and hi_unbounded:
        pw = node.total_weight * acc
        if pw > 0.0:
            pieces.append((True, node, pw, acc))
        return
    eff_acc = acc * node.scale
    if not lo_unbounded and node.key < k_lo:
        _collect_range_pieces(node.right, k_lo, k_hi, eff_acc, False, hi_unbounded, pieces)
        return
    if not hi_unbounded and node.key > k_hi:
        _collect_range_pieces(node.left, k_lo, k_hi, eff_acc, lo_unbounded, False, pieces)
        return
    _collect_range_pieces(node.left, k_lo, k_hi, eff_acc, lo_unbounded, True, pieces)
    sw = node.weight * eff_acc
    if sw > 0.0:
        pieces.append((False, node, sw, eff_acc))
    _collect_range_pieces(node.right, k_lo, k_hi, eff_acc, True, hi_unbounded, pieces)


def _extract_batch_node(
    node: Optional[_Node[K, V]],
    m: int,
    rng: random.Random,
    out: List[Tuple[K, int, float, V]],
) -> Optional[_Node[K, V]]:
    """
    Pruned join-based extraction of all keys receiving >= 1 draw in a
    Binomial-Split of size `m` (used for exact atomic extract_poisson).
    Unselected subtrees (m_child == 0) are pruned in O(1) and reused verbatim!
    """
    if m <= 0 or node is None or node.total_weight <= 0.0:
        return node

    w, l, r = _push(node)
    lw = _wt(l)
    rw = _wt(r)
    denom = lw + w + rw
    if denom <= 0.0:
        return node

    m_l = sample_binomial(m, lw / denom, rng) if lw > 0.0 else 0
    rem = m - m_l
    if rem > 0 and w > 0.0:
        m_self = rem if rw <= 0.0 else sample_binomial(rem, w / (w + rw), rng)
    else:
        m_self = 0
    m_r = rem - m_self

    new_l = _extract_batch_node(l, m_l, rng, out) if m_l > 0 else l
    if m_self > 0:
        out.append((node.key, m_self, w, node.value))
    new_r = _extract_batch_node(r, m_r, rng, out) if m_r > 0 else r

    if m_self > 0:
        return _join_disjoint(new_l, new_r)
    return _join_pivot(new_l, node.key, w, node.value, new_r)


def _iter_inorder(
    node: Optional[_Node[K, V]], acc: float
) -> Iterator[Tuple[K, float, V]]:
    if node is None:
        return
    eff_acc = acc * node.scale
    yield from _iter_inorder(node.left, eff_acc)
    yield (node.key, node.weight * eff_acc, node.value)
    yield from _iter_inorder(node.right, eff_acc)


# ============================================================================
# Public Persistent ScaleSampleTree API
# ============================================================================

class ScaleSampleTree(Generic[K, V]):
    """
    Fully persistent key-ordered map with nonnegative weights supporting:
      - O(1) total_weight, len, scale_all
      - O(log n) lookup, upsert, delete, range_weight, scale_key_range, sample_one
      - O(r log(n/r + 1) + 1) expected exact batch sampling (sample_batch)
      - O(log n + r log(n/r + 1)) expected exact key-range batch & Poisson sampling
      - O(r log(n/r + 1) + 1) expected pruned join-based atomic Poisson extraction
    """

    __slots__ = ("_root",)

    def __init__(self, _root: Optional[_Node[K, V]] = None) -> None:
        self._root = _root

    @classmethod
    def empty(cls) -> ScaleSampleTree[K, V]:
        return cls(None)

    @classmethod
    def from_items(cls, items: List[Tuple[K, float, V]]) -> ScaleSampleTree[K, V]:
        t = cls.empty()
        for k, w, v in items:
            t = t.upsert(k, w, v)
        return t

    def __len__(self) -> int:
        return _sz(self._root)

    def __bool__(self) -> bool:
        return self._root is not None

    @property
    def total_weight(self) -> float:
        return _wt(self._root)

    def lookup(self, key: K) -> Optional[Tuple[float, V]]:
        return _lookup(self._root, key)

    def upsert(self, key: K, weight: float, value: V) -> ScaleSampleTree[K, V]:
        if weight < 0.0:
            raise ValueError("weight must be nonnegative")
        return ScaleSampleTree(_upsert(self._root, key, float(weight), value))

    def delete(self, key: K) -> ScaleSampleTree[K, V]:
        return ScaleSampleTree(_delete(self._root, key))

    def scale_all(self, factor: float) -> ScaleSampleTree[K, V]:
        """O(1) worst-case persistent global multiplicative weight scaling."""
        if factor < 0.0:
            raise ValueError("scale factor must be nonnegative")
        return ScaleSampleTree(_apply_scale(self._root, float(factor)))

    def scale_key_range(self, k_lo: K, k_hi: K, factor: float) -> ScaleSampleTree[K, V]:
        """O(log n) worst-case persistent multiplicative scaling for all keys in [k_lo, k_hi]."""
        if factor < 0.0:
            raise ValueError("scale factor must be nonnegative")
        if self._root is None or k_lo > k_hi or factor == 1.0:
            return self
        f = float(factor)
        left_lt, eq_lo, ge_lo = _split(self._root, k_lo)
        if eq_lo is not None:
            ge_lo = _join_pivot(None, eq_lo[0], eq_lo[1], eq_lo[2], ge_lo)
        mid_lt, eq_hi, right_gt = _split(ge_lo, k_hi)
        if eq_hi is not None:
            mid = _join_pivot(mid_lt, eq_hi[0], eq_hi[1], eq_hi[2], None)
        else:
            mid = mid_lt
        scaled_mid = _apply_scale(mid, f)
        return ScaleSampleTree(_join_disjoint(_join_disjoint(left_lt, scaled_mid), right_gt))

    def range_weight(self, k_lo: K, k_hi: K) -> float:
        """Zero-allocation O(log n) total weight of keys in [k_lo, k_hi]."""
        if self._root is None or k_lo > k_hi:
            return 0.0
        return _range_weight(self._root, k_lo, k_hi, 1.0)

    def sample_one(self, rng: Optional[random.Random] = None) -> Optional[Tuple[K, float, V]]:
        """Zero-allocation O(log n) exact weighted draw."""
        if self._root is None or self._root.total_weight <= 0.0:
            return None
        r = rng if rng is not None else random
        return _sample_one_from_node(self._root, 1.0, r)  # type: ignore[arg-type]

    def sample_batch(
        self, m: int, rng: Optional[random.Random] = None
    ) -> List[Tuple[K, int, float, V]]:
        """
        Exact O(r log(n/r + 1) + 1) expected-time batch sampling with replacement
        of `m` independent draws. Returns [(key, count, eff_weight, value), ...]
        in ascending key order for all keys with count > 0.
        """
        if m <= 0 or self._root is None or self._root.total_weight <= 0.0:
            return []
        r = rng if rng is not None else random
        out: List[Tuple[K, int, float, V]] = []
        _sample_batch_node(self._root, m, 1.0, r, out)  # type: ignore[arg-type]
        return out

    def sample_range_batch(
        self, k_lo: K, k_hi: K, m: int, rng: Optional[random.Random] = None
    ) -> List[Tuple[K, int, float, V]]:
        """
        Zero-tree-allocation O(log n + r log(n/r + 1)) expected-time exact
        batch sampling of `m` draws restricted to keys in [k_lo, k_hi].
        """
        if m <= 0 or self._root is None or k_lo > k_hi or self._root.total_weight <= 0.0:
            return []
        r = rng if rng is not None else random
        pieces: List[Tuple[bool, _Node[K, V], float, float]] = []
        _collect_range_pieces(self._root, k_lo, k_hi, 1.0, False, False, pieces)
        if not pieces:
            return []
        rem_w = sum(p[2] for p in pieces)
        if rem_w <= 0.0:
            return []
        rem_m = m
        out: List[Tuple[K, int, float, V]] = []
        for idx, (is_sub, nd, pw, acc_p) in enumerate(pieces):
            if rem_m <= 0:
                break
            if idx == len(pieces) - 1 or pw >= rem_w:
                m_i = rem_m
            else:
                m_i = sample_binomial(rem_m, pw / rem_w, r)  # type: ignore[arg-type]
            rem_m -= m_i
            rem_w -= pw
            if m_i > 0:
                if is_sub:
                    _sample_batch_node(nd, m_i, acc_p, r, out)  # type: ignore[arg-type]
                else:
                    out.append((nd.key, m_i, pw, nd.value))
        return out

    def sample_poisson(
        self, rate: float, rng: Optional[random.Random] = None
    ) -> List[Tuple[K, int, float, V]]:
        """
        Exact O(r log(n/r + 1) + 1) expected-time Weighted Poisson Sampling.
        Each key i receives independent count N_i ~ Poisson(rate * w_i), and is
        included in the returned list iff N_i >= 1 (Pr[included] = 1 - exp(-rate * w_i)).
        """
        if rate <= 0.0 or self._root is None or self._root.total_weight <= 0.0:
            return []
        r = rng if rng is not None else random
        m = sample_poisson(rate * self._root.total_weight, r)  # type: ignore[arg-type]
        return self.sample_batch(m, r)

    def sample_range_poisson(
        self, k_lo: K, k_hi: K, rate: float, rng: Optional[random.Random] = None
    ) -> List[Tuple[K, int, float, V]]:
        """Exact key-range Weighted Poisson Sampling in O(log n + r log(n/r + 1))."""
        if rate <= 0.0 or self._root is None or k_lo > k_hi:
            return []
        r = rng if rng is not None else random
        rw = self.range_weight(k_lo, k_hi)
        if rw <= 0.0:
            return []
        m = sample_poisson(rate * rw, r)  # type: ignore[arg-type]
        return self.sample_range_batch(k_lo, k_hi, m, r)

    def extract_poisson(
        self, rate: float, rng: Optional[random.Random] = None
    ) -> Tuple[List[Tuple[K, int, float, V]], ScaleSampleTree[K, V]]:
        """
        Exact O(r log(n/r + 1) + 1) expected-time pruned join-based atomic
        Weighted Poisson Sampling & Removal: returns (sampled_items, new_tree)
        with all sampled keys removed in a single persistent pass.
        """
        if rate <= 0.0 or self._root is None or self._root.total_weight <= 0.0:
            return [], self
        r = rng if rng is not None else random
        m = sample_poisson(rate * self._root.total_weight, r)  # type: ignore[arg-type]
        if m == 0:
            return [], self
        out: List[Tuple[K, int, float, V]] = []
        new_root = _extract_batch_node(self._root, m, r, out)  # type: ignore[arg-type]
        return out, ScaleSampleTree(new_root)

    def items(self) -> List[Tuple[K, float, V]]:
        return list(_iter_inorder(self._root, 1.0))
