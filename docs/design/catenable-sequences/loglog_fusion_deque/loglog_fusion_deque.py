"""
LogLogFusionDeque (LLFD): Parametric Buffered Acted Fusion-Spine Deque.

Achieves a new Pareto-optimal trade-off on the Word-RAM (w = Theta(log n))
by setting branching factor B = Theta(log log n) (default B = 4, where every
degree <= 2B = 8 FusionRangeNode fits inside a single native 64-bit word)
and adding measured 2-3 finger buffers at both ends:

  - push_left / push_right / pop_left / pop_right : O(1) amortized (persistent!)
  - measure_all / reverse / apply_all / equals    : O(1) worst-case
  - concat(D1, D2)                                : O(B + log log n) = O(log log n) amortized
  - index(i) / query_range(l, r) / is_palindrome  : O(log n / log B) = O(log n / log log log n) w.c.
  - split_at(i) / apply_range / reverse_range     : O(B log n / log B) = O(log n * log log n / log log log n) w.c.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Generic, Iterable, List, Optional, Sequence, Tuple, TypeVar

T = TypeVar("T")
M = TypeVar("M")
A = TypeVar("A")


# ============================================================================
# Part 1: Dualized Monoid & Involutive Action Algebra
# ============================================================================

@dataclass(frozen=True, slots=True)
class DualSummary(Generic[M]):
    size: int
    fwd: M
    rev: M


@dataclass(frozen=True, slots=True)
class ActedMonoid(Generic[T, M, A]):
    m_id: M
    m_combine: Callable[[M, M], M]
    m_elem: Callable[[T], M]
    a_id: A
    a_compose: Callable[[A, A], A]
    a_apply_elem: Callable[[A, T], T]
    a_apply_summary: Callable[[A, int, M], M]

    def dual_id(self) -> DualSummary[M]:
        return DualSummary(0, self.m_id, self.m_id)

    def dual_elem(self, x: T) -> DualSummary[M]:
        mx = self.m_elem(x)
        return DualSummary(1, mx, mx)

    def dual_combine(self, l: DualSummary[M], r: DualSummary[M]) -> DualSummary[M]:
        if l.size == 0:
            return r
        if r.size == 0:
            return l
        return DualSummary(
            l.size + r.size,
            self.m_combine(l.fwd, r.fwd),
            self.m_combine(r.rev, l.rev),
        )

    def dual_apply_tag(self, rev: bool, act: A, d: DualSummary[M]) -> DualSummary[M]:
        if d.size == 0:
            return d
        f, r = (d.rev, d.fwd) if rev else (d.fwd, d.rev)
        if act != self.a_id:
            f = self.a_apply_summary(act, d.size, f)
            r = self.a_apply_summary(act, d.size, r)
        return DualSummary(d.size, f, r)

    def tag_compose(self, rev_out: bool, act_out: A, rev_in: bool, act_in: A) -> Tuple[bool, A]:
        return (rev_out ^ rev_in), self.a_compose(act_out, act_in)


P1 = (1 << 61) - 1
P2 = (1 << 31) - 1
BASE1 = 1315423911
BASE2 = 2654435761


def make_cdfr_fingerprint_monoid() -> ActedMonoid[int, Tuple[int, int, int], None]:
    def combine(l: Tuple[int, int, int], r: Tuple[int, int, int]) -> Tuple[int, int, int]:
        if l[0] == 0:
            return r
        if r[0] == 0:
            return l
        p1 = pow(BASE1, r[0], P1)
        p2 = pow(BASE2, r[0], P2)
        return (l[0] + r[0], (l[1] * p1 + r[1]) % P1, (l[2] * p2 + r[2]) % P2)

    return ActedMonoid(
        m_id=(0, 0, 0),
        m_combine=combine,
        m_elem=lambda x: (1, (x + 1) % P1, (x + 1) % P2),
        a_id=None,
        a_compose=lambda _o, _i: None,
        a_apply_elem=lambda _a, x: x,
        a_apply_summary=lambda _a, _sz, m: m,
    )


def make_affine_sum_monoid() -> ActedMonoid[int, int, Tuple[int, int]]:
    return ActedMonoid(
        m_id=0,
        m_combine=lambda x, y: x + y,
        m_elem=lambda x: x,
        a_id=(1, 0),
        a_compose=lambda o, i: (o[0] * i[0], o[0] * i[1] + o[1]),
        a_apply_elem=lambda act, x: act[0] * x + act[1],
        a_apply_summary=lambda act, sz, s: act[0] * s + act[1] * sz,
    )


# ============================================================================
# Part 2: Single-Word 64-Bit SWAR FusionRangeNode (for B=4, k <= 8 -> <= 64 bits)
# ============================================================================

def _extract_sketch(x: int, dist_bits: Tuple[int, ...]) -> int:
    sk = 0
    for i, b in enumerate(dist_bits):
        if (x >> b) & 1:
            sk |= 1 << i
    return sk


@dataclass(frozen=True, slots=True)
class FusionRangeNode(Generic[M]):
    keys: Tuple[int, ...]
    dist_bits: Tuple[int, ...]
    r: int
    packed_sketches: int
    ones_mask: int
    guard_mask: int
    k: int
    pref: Tuple[DualSummary[M], ...]
    suff: Tuple[DualSummary[M], ...]
    seg: Tuple[DualSummary[M], ...]

    @classmethod
    def build(cls, summaries: Sequence[DualSummary[M]], am: ActedMonoid[Any, M, Any]) -> FusionRangeNode[M]:
        k = len(summaries)
        assert k >= 1
        keys_list: List[int] = []
        acc = 0
        for s in summaries:
            acc += s.size
            keys_list.append(acc)
        keys = tuple(keys_list)

        if k == 1:
            dist_bits: Tuple[int, ...] = ()
            r, packed, ones, guards = 0, 1, 1, 1
        else:
            bset = set()
            for j in range(k - 1):
                bset.add((keys[j] ^ keys[j + 1]).bit_length() - 1)
            dist_bits = tuple(sorted(bset))
            r = len(dist_bits)
            field = r + 1
            packed = ones = guards = 0
            for j, s_val in enumerate(keys):
                sk = _extract_sketch(s_val, dist_bits)
                shift = j * field
                packed |= ((1 << r) | sk) << shift
                ones |= 1 << shift
                guards |= 1 << (shift + r)
            # For B = 4 (k <= 8), the entire packed sketch fits strictly in a single 64-bit word!
            if k <= 8:
                assert packed < (1 << 64) and ones < (1 << 64) and guards < (1 << 64)

        pref_l: List[DualSummary[M]] = [am.dual_id()]
        for s in summaries:
            pref_l.append(am.dual_combine(pref_l[-1], s))
        suff_l: List[DualSummary[M]] = [am.dual_id()] * (k + 1)
        for j in range(k - 1, -1, -1):
            suff_l[j] = am.dual_combine(summaries[j], suff_l[j + 1])

        seg_l: List[DualSummary[M]] = [am.dual_id()] * (2 * k)
        for j in range(k):
            seg_l[k + j] = summaries[j]
        for j in range(k - 1, 0, -1):
            seg_l[j] = am.dual_combine(seg_l[2 * j], seg_l[2 * j + 1])

        return cls(keys, dist_bits, r, packed, ones, guards, k, tuple(pref_l), tuple(suff_l), tuple(seg_l))

    def _swar_rank(self, sketch_val: int) -> int:
        diff = (self.packed_sketches - sketch_val * self.ones_mask) & self.guard_mask
        if diff == 0:
            return self.k
        lsb_pos = (diff & -diff).bit_length() - 1
        return lsb_pos // (self.r + 1)

    def route(self, q: int) -> Tuple[int, int]:
        if self.k == 1:
            return 0, q
        sk_q = _extract_sketch(q, self.dist_bits)
        j0 = self._swar_rank(sk_q)
        if j0 == 0:
            best_key = self.keys[0]
        elif j0 >= self.k:
            best_key = self.keys[self.k - 1]
        else:
            k_lo, k_hi = self.keys[j0 - 1], self.keys[j0]
            best_key = k_lo if (q ^ k_lo) < (q ^ k_hi) else k_hi

        if q == best_key:
            idx = j0 if (j0 < self.k and self.keys[j0] == q) else (j0 - 1)
            j = idx + 1
            return j, q - self.keys[j - 1]

        c = (q ^ best_key).bit_length() - 1
        if (q >> c) & 1:
            q_adj = (q & ~((1 << (c + 1)) - 1)) | ((1 << c) - 1)
            j = self._swar_rank(_extract_sketch(q_adj, self.dist_bits) + 1)
        else:
            q_adj = (q & ~((1 << (c + 1)) - 1)) | (1 << c)
            j = self._swar_rank(_extract_sketch(q_adj, self.dist_bits))
        prev = self.keys[j - 1] if j > 0 else 0
        return j, q - prev

    def range_summary(self, lo: int, hi: int, am: ActedMonoid[Any, M, Any]) -> DualSummary[M]:
        if lo >= hi:
            return am.dual_id()
        if lo == 0:
            return self.pref[hi]
        if hi == self.k:
            return self.suff[lo]
        res_l = am.dual_id()
        res_r = am.dual_id()
        l = lo + self.k
        r = hi + self.k
        while l < r:
            if l & 1:
                res_l = am.dual_combine(res_l, self.seg[l])
                l += 1
            if r & 1:
                r -= 1
                res_r = am.dual_combine(self.seg[r], res_r)
            l >>= 1
            r >>= 1
        return am.dual_combine(res_l, res_r)


# ============================================================================
# Part 3: Acted 2-3 Finger Tree (for O(1)-tag Spines AND O(1) Front/Back Buffers)
# ============================================================================

@dataclass(frozen=True, slots=True)
class _SNode:
    levels: int
    dual: DualSummary[Any]
    items: Tuple[Any, ...]
    rev: bool
    act: Any


@dataclass(frozen=True, slots=True)
class _SEmpty:
    pass


@dataclass(frozen=True, slots=True)
class _SSingle:
    levels: int
    dual: DualSummary[Any]
    elem: Any


@dataclass(frozen=True, slots=True)
class _SDeep:
    levels: int
    dual: DualSummary[Any]
    pr: Tuple[Any, ...]
    mid: Any
    sf: Tuple[Any, ...]
    rev: bool
    act: Any


_S_EMPTY = _SEmpty()


def _sm(t: Any, am: ActedMonoid[Any, Any, Any]) -> Tuple[int, DualSummary[Any]]:
    if isinstance(t, _SEmpty):
        return 0, am.dual_id()
    return t.levels, t.dual


def _apply_item_tag(x: Any, rev: bool, act: Any, am: ActedMonoid[Any, Any, Any]) -> Any:
    if not rev and act == am.a_id:
        return x
    if isinstance(x, _SNode):
        nr, na = am.tag_compose(rev, act, x.rev, x.act)
        return _SNode(x.levels, am.dual_apply_tag(rev, act, x.dual), x.items, nr, na)
    if isinstance(x, _ALevel):
        nr, na = am.tag_compose(rev, act, x.rev, x.act)
        return _ALevel(x.rank, am.dual_apply_tag(rev, act, x.dual), x.digit, x.router, nr, na)
    return _apply_node_tag(x, rev, act, am)


def _s_apply_tag(t: Any, rev: bool, act: Any, am: ActedMonoid[Any, Any, Any]) -> Any:
    if isinstance(t, _SEmpty) or (not rev and act == am.a_id):
        return t
    if isinstance(t, _SSingle):
        ne = _apply_item_tag(t.elem, rev, act, am)
        return _SSingle(t.levels, ne.dual, ne)
    nr, na = am.tag_compose(rev, act, t.rev, t.act)
    return _SDeep(t.levels, am.dual_apply_tag(rev, act, t.dual), t.pr, t.mid, t.sf, nr, na)


def _s_push_down_node(nd: _SNode, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, ...]:
    if not nd.rev and nd.act == am.a_id:
        return nd.items
    its = nd.items[::-1] if nd.rev else nd.items
    return tuple(_apply_item_tag(c, nd.rev, nd.act, am) for c in its)


def _s_push_down_deep(t: _SDeep, am: ActedMonoid[Any, Any, Any]) -> Tuple[Tuple[Any, ...], Any, Tuple[Any, ...]]:
    if not t.rev and t.act == am.a_id:
        return t.pr, t.mid, t.sf
    if t.rev:
        pr = tuple(_apply_item_tag(c, True, t.act, am) for c in reversed(t.sf))
        sf = tuple(_apply_item_tag(c, True, t.act, am) for c in reversed(t.pr))
    else:
        pr = tuple(_apply_item_tag(c, False, t.act, am) for c in t.pr)
        sf = tuple(_apply_item_tag(c, False, t.act, am) for c in t.sf)
    mid = _s_apply_tag(t.mid, t.rev, t.act, am)
    return pr, mid, sf


def _sdm(d: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> Tuple[int, DualSummary[Any]]:
    lv = 0
    acc = am.dual_id()
    for x in d:
        lv += x.levels if is_node else 1
        acc = am.dual_combine(acc, x.dual)
    return lv, acc


def _s_mk_node(items: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> _SNode:
    lv, du = _sdm(items, is_node, am)
    return _SNode(lv, du, items, False, am.a_id)


def _s_mk_deep(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> _SDeep:
    l1, d1 = _sdm(pr, is_node, am)
    l2, d2 = _sm(mid, am)
    l3, d3 = _sdm(sf, is_node, am)
    return _SDeep(l1 + l2 + l3, am.dual_combine(am.dual_combine(d1, d2), d3), pr, mid, sf, False, am.a_id)


def _s_push_l(t: Any, x: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Any:
    if isinstance(t, _SEmpty):
        return _SSingle(x.levels if is_node else 1, x.dual, x)
    if isinstance(t, _SSingle):
        return _s_mk_deep((x,), _S_EMPTY, (t.elem,), is_node, am)
    pr, mid, sf = _s_push_down_deep(t, am)
    if len(pr) < 4:
        return _s_mk_deep((x,) + pr, mid, sf, is_node, am)
    a, b, c, d = pr
    return _s_mk_deep((x, a), _s_push_l(mid, _s_mk_node((b, c, d), is_node, am), am, True), sf, is_node, am)


def _s_push_r(t: Any, x: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Any:
    if isinstance(t, _SEmpty):
        return _SSingle(x.levels if is_node else 1, x.dual, x)
    if isinstance(t, _SSingle):
        return _s_mk_deep((t.elem,), _S_EMPTY, (x,), is_node, am)
    pr, mid, sf = _s_push_down_deep(t, am)
    if len(sf) < 4:
        return _s_mk_deep(pr, mid, sf + (x,), is_node, am)
    a, b, c, d = sf
    return _s_mk_deep(pr, _s_push_r(mid, _s_mk_node((a, b, c), is_node, am), am, True), (d, x), is_node, am)


def _s_from_d(d: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> Any:
    t: Any = _S_EMPTY
    for x in d:
        t = _s_push_r(t, x, am, is_node)
    return t


def _s_pop_l(t: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Tuple[Any, Any]:
    if isinstance(t, _SSingle):
        return t.elem, _S_EMPTY
    pr, mid, sf = _s_push_down_deep(t, am)
    if len(pr) > 1:
        return pr[0], _s_mk_deep(pr[1:], mid, sf, is_node, am)
    if isinstance(mid, _SEmpty):
        return pr[0], _s_from_d(sf, is_node, am)
    nd, nm = _s_pop_l(mid, am, True)
    return pr[0], _s_mk_deep(_s_push_down_node(nd, am), nm, sf, is_node, am)


def _s_pop_r(t: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Tuple[Any, Any]:
    if isinstance(t, _SSingle):
        return _S_EMPTY, t.elem
    pr, mid, sf = _s_push_down_deep(t, am)
    if len(sf) > 1:
        return _s_mk_deep(pr, mid, sf[:-1], is_node, am), sf[-1]
    if isinstance(mid, _SEmpty):
        return _s_from_d(pr, is_node, am), sf[0]
    nm, nd = _s_pop_r(mid, am, True)
    return _s_mk_deep(pr, nm, _s_push_down_node(nd, am), is_node, am), sf[0]


def _s_nodes(xs: List[Any], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> List[_SNode]:
    n, i, out = len(xs), 0, []
    while n - i > 4:
        out.append(_s_mk_node((xs[i], xs[i + 1], xs[i + 2]), is_node, am))
        i += 3
    rem = n - i
    if rem == 2:
        out.append(_s_mk_node((xs[i], xs[i + 1]), is_node, am))
    elif rem == 3:
        out.append(_s_mk_node((xs[i], xs[i + 1], xs[i + 2]), is_node, am))
    elif rem == 4:
        out.append(_s_mk_node((xs[i], xs[i + 1]), is_node, am))
        out.append(_s_mk_node((xs[i + 2], xs[i + 3]), is_node, am))
    return out


def _s_app3(t1: Any, mid: List[Any], t2: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Any:
    if isinstance(t1, _SEmpty):
        r = t2
        for x in reversed(mid):
            r = _s_push_l(r, x, am, is_node)
        return r
    if isinstance(t2, _SEmpty):
        r = t1
        for x in mid:
            r = _s_push_r(r, x, am, is_node)
        return r
    if isinstance(t1, _SSingle):
        r = t2
        for x in reversed(mid):
            r = _s_push_l(r, x, am, is_node)
        return _s_push_l(r, t1.elem, am, is_node)
    if isinstance(t2, _SSingle):
        r = t1
        for x in mid:
            r = _s_push_r(r, x, am, is_node)
        return _s_push_r(r, t2.elem, am, is_node)
    pr1, m1, sf1 = _s_push_down_deep(t1, am)
    pr2, m2, sf2 = _s_push_down_deep(t2, am)
    comb = list(sf1) + mid + list(pr2)
    return _s_mk_deep(pr1, _s_app3(m1, _s_nodes(comb, is_node, am), m2, am, True), sf2, is_node, am)


def _s_concat(t1: Any, t2: Any, am: ActedMonoid[Any, Any, Any]) -> Any:
    return _s_app3(t1, [], t2, am, False)


def _s_deep_l(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> Any:
    if pr:
        return _s_mk_deep(pr, mid, sf, is_node, am)
    if isinstance(mid, _SEmpty):
        return _s_from_d(sf, is_node, am)
    nd, nm = _s_pop_l(mid, am, True)
    return _s_mk_deep(_s_push_down_node(nd, am), nm, sf, is_node, am)


def _s_deep_r(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> Any:
    if sf:
        return _s_mk_deep(pr, mid, sf, is_node, am)
    if isinstance(mid, _SEmpty):
        return _s_from_d(pr, is_node, am)
    nm, nd = _s_pop_r(mid, am, True)
    return _s_mk_deep(pr, nm, _s_push_down_node(nd, am), is_node, am)


def _s_split_size(target: int, acc: int, t: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Tuple[Any, Any, Any]:
    if isinstance(t, _SSingle):
        return _S_EMPTY, t.elem, _S_EMPTY
    pr, mid, sf = _s_push_down_deep(t, am)
    ps = _sdm(pr, is_node, am)[1].size
    if acc + ps > target:
        cur = acc
        for i, x in enumerate(pr):
            if cur + x.dual.size > target:
                return _s_from_d(pr[:i], is_node, am), x, _s_deep_l(pr[i + 1:], mid, sf, is_node, am)
            cur += x.dual.size
    ms = _sm(mid, am)[1].size
    if acc + ps + ms > target:
        ml, xs, mr = _s_split_size(target, acc + ps, mid, am, True)
        xs_items = _s_push_down_node(xs, am)
        cur = acc + ps + _sm(ml, am)[1].size
        for i, x in enumerate(xs_items):
            if cur + x.dual.size > target:
                return _s_deep_r(pr, ml, xs_items[:i], is_node, am), x, _s_deep_l(xs_items[i + 1:], mr, sf, is_node, am)
            cur += x.dual.size
    cur = acc + ps + ms
    for i, x in enumerate(sf):
        if cur + x.dual.size > target:
            return _s_deep_r(pr, mid, sf[:i], is_node, am), x, _s_from_d(sf[i + 1:], is_node, am)
        cur += x.dual.size
    raise AssertionError("Unreachable")


def _s_split_levels_tree(k: int, acc: int, t: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Tuple[Any, Any, Any]:
    if isinstance(t, _SSingle):
        return _S_EMPTY, t.elem, _S_EMPTY
    pr, mid, sf = _s_push_down_deep(t, am)
    pl = _sdm(pr, is_node, am)[0]
    if acc + pl > k:
        cur = acc
        for i, x in enumerate(pr):
            xl = x.levels if is_node else 1
            if cur + xl > k:
                return _s_from_d(pr[:i], is_node, am), x, _s_deep_l(pr[i + 1:], mid, sf, is_node, am)
            cur += xl
    ml_tot = _sm(mid, am)[0]
    if acc + pl + ml_tot > k:
        ml, xs, mr = _s_split_levels_tree(k, acc + pl, mid, am, True)
        xs_items = _s_push_down_node(xs, am)
        cur = acc + pl + _sm(ml, am)[0]
        for i, x in enumerate(xs_items):
            xl = x.levels if is_node else 1
            if cur + xl > k:
                return _s_deep_r(pr, ml, xs_items[:i], is_node, am), x, _s_deep_l(xs_items[i + 1:], mr, sf, is_node, am)
            cur += xl
    cur = acc + pl + ml_tot
    for i, x in enumerate(sf):
        xl = x.levels if is_node else 1
        if cur + xl > k:
            return _s_deep_r(pr, mid, sf[:i], is_node, am), x, _s_from_d(sf[i + 1:], is_node, am)
        cur += xl
    raise AssertionError("Unreachable")


def _s_split_levels(t: Any, k: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, Any]:
    if isinstance(t, _SEmpty) or k <= 0:
        return _S_EMPTY, t
    if k >= _sm(t, am)[0]:
        return t, _S_EMPTY
    l, x, r = _s_split_levels_tree(k, 0, t, am, False)
    return l, _s_push_l(r, x, am, False)


def _s_to_list(t: Any, am: ActedMonoid[Any, Any, Any]) -> List[Any]:
    out: List[Any] = []

    def emit(x: Any, rev: bool, act: Any) -> None:
        if isinstance(x, _SNode):
            nr, na = am.tag_compose(rev, act, x.rev, x.act)
            its = x.items[::-1] if nr else x.items
            for c in its:
                emit(c, nr, na)
        else:
            out.append(_apply_item_tag(x, rev, act, am))

    def walk(nd: Any, rev: bool, act: Any) -> None:
        if isinstance(nd, _SEmpty):
            return
        if isinstance(nd, _SSingle):
            emit(nd.elem, rev, act)
            return
        nr, na = am.tag_compose(rev, act, nd.rev, nd.act)
        if not nr:
            for x in nd.pr:
                emit(x, False, na)
            walk(nd.mid, False, na)
            for x in nd.sf:
                emit(x, False, na)
        else:
            for x in reversed(nd.sf):
                emit(x, True, na)
            walk(nd.mid, True, na)
            for x in reversed(nd.pr):
                emit(x, True, na)

    walk(t, False, am.a_id)
    return out


# ============================================================================
# Part 4: Nodes, Levels, and Core Operations (Rank >= 1 in Core, Rank 0 in Buffers)
# ============================================================================

@dataclass(frozen=True, slots=True)
class _ALeaf:
    rank: int
    dual: DualSummary[Any]
    value: Any


@dataclass(frozen=True, slots=True)
class _ABranch:
    rank: int
    dual: DualSummary[Any]
    children: Tuple[Any, ...]
    router: FusionRangeNode[Any]
    rev: bool
    act: Any


@dataclass(frozen=True, slots=True)
class _ACompound:
    rank: int
    dual: DualSummary[Any]
    r_spine: Any
    l_spine: Any
    rev: bool
    act: Any


@dataclass(frozen=True, slots=True)
class _ALevel:
    rank: int
    dual: DualSummary[Any]
    digit: Tuple[Any, ...]
    router: FusionRangeNode[Any]
    rev: bool
    act: Any


def _apply_node_tag(nd: Any, rev: bool, act: Any, am: ActedMonoid[Any, Any, Any]) -> Any:
    if not rev and act == am.a_id:
        return nd
    if isinstance(nd, _ALeaf):
        nv = am.a_apply_elem(act, nd.value)
        return _ALeaf(0, am.dual_elem(nv), nv)
    nr, na = am.tag_compose(rev, act, nd.rev, nd.act)
    ndual = am.dual_apply_tag(rev, act, nd.dual)
    if isinstance(nd, _ABranch):
        return _ABranch(nd.rank, ndual, nd.children, nd.router, nr, na)
    assert isinstance(nd, _ACompound)
    return _ACompound(nd.rank, ndual, nd.r_spine, nd.l_spine, nr, na)


def _materialize_level_digit(lvl: _ALevel, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, ...]:
    if not lvl.rev and lvl.act == am.a_id:
        return lvl.digit
    ch = lvl.digit[::-1] if lvl.rev else lvl.digit
    return tuple(_apply_node_tag(c, lvl.rev, lvl.act, am) for c in ch)


def _make_alevel(rank: int, digit: Tuple[Any, ...], am: ActedMonoid[Any, Any, Any]) -> _ALevel:
    sums = [nd.dual for nd in digit]
    router = FusionRangeNode.build(sums, am)
    return _ALevel(rank, router.pref[-1], digit, router, False, am.a_id)


def _make_abranch(rank: int, children: Tuple[Any, ...], am: ActedMonoid[Any, Any, Any]) -> _ABranch:
    sums = [ch.dual for ch in children]
    router = FusionRangeNode.build(sums, am)
    return _ABranch(rank, router.pref[-1], children, router, False, am.a_id)


def _make_acompound(rank: int, r_spine: Any, l_spine: Any, am: ActedMonoid[Any, Any, Any]) -> _ACompound:
    # r_spine and l_spine each have `rank - 1` levels (ranks rank-1 .. 1 and 1 .. rank-1)
    rl, rd = _sm(r_spine, am)
    ll, ld = _sm(l_spine, am)
    assert rl == rank - 1 and ll == rank - 1
    return _ACompound(rank, am.dual_combine(rd, ld), r_spine, l_spine, False, am.a_id)


def _group_anodes(rank: int, nodes: Sequence[Any], B: int, am: ActedMonoid[Any, Any, Any]) -> List[_ABranch]:
    half = B // 2
    n, i, out = len(nodes), 0, []
    while n - i > B:
        if n - i < B + half:
            mid = (n - i) // 2
            out.append(_make_abranch(rank, tuple(nodes[i:i + mid]), am))
            out.append(_make_abranch(rank, tuple(nodes[i + mid:]), am))
            return out
        out.append(_make_abranch(rank, tuple(nodes[i:i + B]), am))
        i += B
    out.append(_make_abranch(rank, tuple(nodes[i:]), am))
    return out


def _unpack_anode(nd: Any, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, ...]:
    if isinstance(nd, _ABranch):
        ch = nd.children[::-1] if nd.rev else nd.children
        return tuple(_apply_node_tag(c, nd.rev, nd.act, am) for c in ch)
    assert isinstance(nd, _ACompound)
    lvl_r, r_rest = _s_pop_l(nd.r_spine, am)
    l_rest, lvl_l = _s_pop_r(nd.l_spine, am)
    d_r = _materialize_level_digit(lvl_r, am)
    d_l = _materialize_level_digit(lvl_l, am)
    if nd.rank == 2:
        raw = d_r + d_l
    else:
        raw = d_r + (_make_acompound(nd.rank - 1, r_rest, l_rest, am),) + d_l
    if nd.rev:
        raw = raw[::-1]
    return tuple(_apply_node_tag(c, nd.rev, nd.act, am) for c in raw)


def _split_regrow_a(rank: int, comb: Tuple[Any, ...], B: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[_ALevel, Tuple[Any, ...], _ALevel]:
    half = B // 2
    return _make_alevel(rank, comb[:half], am), comb[half:-half], _make_alevel(rank, comb[-half:], am)


# Core spine heights: h >= 1 means top holds rank-h nodes, l_spine has h-1 levels (ranks 1..h-1),
# r_spine has h-1 levels (ranks h-1..1). Empty core has h = 0, top = (), l_spine = r_spine = Empty.

def _core_push_l_high(l_high: Any, top: Tuple[Any, ...], r_spine: Any, h: int, nd: Any, B: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    max_d = 2 * B
    if h == 0:
        return _S_EMPTY, (nd,), _S_EMPTY, nd.rank
    if isinstance(l_high, _SEmpty):
        if len(top) < max_d:
            return _S_EMPTY, (nd,) + top, r_spine, h
        comb = (nd,) + top
        ld, mid, rd = _split_regrow_a(h, comb, B, am)
        return _s_push_l(_S_EMPTY, ld, am), tuple(_group_anodes(h + 1, mid, B, am)), _s_push_l(r_spine, rd, am), h + 1
    lvl, l_rest = _s_pop_l(l_high, am)
    dig = _materialize_level_digit(lvl, am)
    if len(dig) < max_d:
        return _s_push_l(l_rest, _make_alevel(lvl.rank, (nd,) + dig, am), am), top, r_spine, h
    comb = (nd,) + dig
    keep = _make_alevel(lvl.rank, comb[:B + 1], am)
    carry = _make_abranch(lvl.rank + 1, comb[B + 1:], am)
    nl, nt, nr, nh = _core_push_l_high(l_rest, top, r_spine, h, carry, B, am)
    return _s_push_l(nl, keep, am), nt, nr, nh


def _core_push_r_high(l_spine: Any, top: Tuple[Any, ...], r_high: Any, h: int, nd: Any, B: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    max_d = 2 * B
    if h == 0:
        return _S_EMPTY, (nd,), _S_EMPTY, nd.rank
    if isinstance(r_high, _SEmpty):
        if len(top) < max_d:
            return l_spine, top + (nd,), _S_EMPTY, h
        comb = top + (nd,)
        ld, mid, rd = _split_regrow_a(h, comb, B, am)
        return _s_push_r(l_spine, ld, am), tuple(_group_anodes(h + 1, mid, B, am)), _s_push_r(_S_EMPTY, rd, am), h + 1
    r_rest, lvl = _s_pop_r(r_high, am)
    dig = _materialize_level_digit(lvl, am)
    if len(dig) < max_d:
        return l_spine, top, _s_push_r(r_rest, _make_alevel(lvl.rank, dig + (nd,), am), am), h
    comb = dig + (nd,)
    carry = _make_abranch(lvl.rank + 1, comb[:B], am)
    keep = _make_alevel(lvl.rank, comb[B:], am)
    nl, nt, nr, nh = _core_push_r_high(l_spine, top, r_rest, h, carry, B, am)
    return nl, nt, _s_push_r(nr, keep, am), nh


def _core_pop_l_high(l_high: Any, top: Tuple[Any, ...], r_spine: Any, h: int, B: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, Any, Tuple[Any, ...], Any, int]:
    half, max_d = B // 2, 2 * B
    if isinstance(l_high, _SEmpty):
        if len(top) > 1:
            return top[0], _S_EMPTY, top[1:], r_spine, h
        popped = top[0]
        if h == 1:
            return popped, _S_EMPTY, (), _S_EMPTY, 0
        lvl_r, new_r = _s_pop_l(r_spine, am)
        return popped, _S_EMPTY, _materialize_level_digit(lvl_r, am), new_r, h - 1
    lvl, l_rest = _s_pop_l(l_high, am)
    dig = _materialize_level_digit(lvl, am)
    if len(dig) > half:
        return dig[0], _s_push_l(l_rest, _make_alevel(lvl.rank, dig[1:], am), am), top, r_spine, h
    head = dig[0]
    borrowed, new_rest, new_top, new_r, new_h = _core_pop_l_high(l_rest, top, r_spine, h, B, am)
    unpacked = dig[1:] + _unpack_anode(borrowed, am)
    if new_h == lvl.rank:
        comb = unpacked + new_top
        if len(comb) <= max_d:
            return head, _S_EMPTY, comb, new_r, new_h
        ld, mid, rd = _split_regrow_a(lvl.rank, comb, B, am)
        return head, _s_push_l(_S_EMPTY, ld, am), tuple(_group_anodes(lvl.rank + 1, mid, B, am)), _s_push_l(new_r, rd, am), lvl.rank + 1
    if len(unpacked) <= max_d:
        return head, _s_push_l(new_rest, _make_alevel(lvl.rank, unpacked, am), am), new_top, new_r, new_h
    keep = _make_alevel(lvl.rank, unpacked[:B], am)
    for br in reversed(_group_anodes(lvl.rank + 1, unpacked[B:], B, am)):
        new_rest, new_top, new_r, new_h = _core_push_l_high(new_rest, new_top, new_r, new_h, br, B, am)
    return head, _s_push_l(new_rest, keep, am), new_top, new_r, new_h


def _core_pop_r_high(l_spine: Any, top: Tuple[Any, ...], r_high: Any, h: int, B: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, Tuple[Any, ...], Any, int, Any]:
    half, max_d = B // 2, 2 * B
    if isinstance(r_high, _SEmpty):
        if len(top) > 1:
            return l_spine, top[:-1], _S_EMPTY, h, top[-1]
        popped = top[0]
        if h == 1:
            return _S_EMPTY, (), _S_EMPTY, 0, popped
        new_l, lvl_l = _s_pop_r(l_spine, am)
        return new_l, _materialize_level_digit(lvl_l, am), _S_EMPTY, h - 1, popped
    r_rest, lvl = _s_pop_r(r_high, am)
    dig = _materialize_level_digit(lvl, am)
    if len(dig) > half:
        return l_spine, top, _s_push_r(r_rest, _make_alevel(lvl.rank, dig[:-1], am), am), h, dig[-1]
    tail = dig[-1]
    new_l, new_top, new_rest, new_h, borrowed = _core_pop_r_high(l_spine, top, r_rest, h, B, am)
    unpacked = _unpack_anode(borrowed, am) + dig[:-1]
    if new_h == lvl.rank:
        comb = new_top + unpacked
        if len(comb) <= max_d:
            return new_l, comb, _S_EMPTY, new_h, tail
        ld, mid, rd = _split_regrow_a(lvl.rank, comb, B, am)
        return _s_push_r(new_l, ld, am), tuple(_group_anodes(lvl.rank + 1, mid, B, am)), _s_push_r(_S_EMPTY, rd, am), lvl.rank + 1, tail
    if len(unpacked) <= max_d:
        return new_l, new_top, _s_push_r(new_rest, _make_alevel(lvl.rank, unpacked, am), am), new_h, tail
    keep = _make_alevel(lvl.rank, unpacked[-B:], am)
    for br in _group_anodes(lvl.rank + 1, unpacked[:-B], B, am):
        new_l, new_top, new_rest, new_h = _core_push_r_high(new_l, new_top, new_rest, new_h, br, B, am)
    return new_l, new_top, _s_push_r(new_rest, keep, am), new_h, tail


# ---- Indexing & Range Queries ----------------------------------------------

def _index_level(lvl: _ALevel, idx: int, rev: bool, act: Any, am: ActedMonoid[Any, Any, Any]) -> Any:
    cur_rev, cur_act = am.tag_compose(rev, act, lvl.rev, lvl.act)
    p_idx = (lvl.dual.size - 1) - idx if cur_rev else idx
    j, rem = lvl.router.route(p_idx)
    child = lvl.digit[j]
    c_idx = (child.dual.size - 1) - rem if cur_rev else rem
    return _index_anode(c_idx, child, cur_rev, cur_act, am)


def _index_anode(idx: int, nd: Any, rev: bool, act: Any, am: ActedMonoid[Any, Any, Any]) -> Any:
    rem = idx
    cur_rev, cur_act = rev, act
    while not isinstance(nd, _ALeaf):
        cur_rev, cur_act = am.tag_compose(cur_rev, cur_act, nd.rev, nd.act)
        if cur_rev:
            rem = (nd.dual.size - 1) - rem
        if isinstance(nd, _ABranch):
            j, rem = nd.router.route(rem)
            child = nd.children[j]
            if cur_rev:
                rem = (child.dual.size - 1) - rem
            nd = child
        else:
            assert isinstance(nd, _ACompound)
            r_sz = _sm(nd.r_spine, am)[1].size
            if rem < r_sz:
                lp, lvl, _ = _s_split_size(rem, 0, nd.r_spine, am)
                rem -= _sm(lp, am)[1].size
            else:
                rem -= r_sz
                lp, lvl, _ = _s_split_size(rem, 0, nd.l_spine, am)
                rem -= _sm(lp, am)[1].size
            # lvl already had spine tags pushed down during _s_split_size; combine with cur_rev/cur_act
            lvl_idx = (lvl.dual.size - 1) - rem if cur_rev else rem
            return _index_level(lvl, lvl_idx, cur_rev, cur_act, am)
    return am.a_apply_elem(cur_act, nd.value)


def _query_level_range(lvl: _ALevel, lo: int, hi: int, am: ActedMonoid[Any, Any, Any]) -> DualSummary[Any]:
    if lo >= hi:
        return am.dual_id()
    sz = lvl.dual.size
    if lo == 0 and hi == sz:
        return lvl.dual
    p_lo, p_hi = (sz - hi, sz - lo) if lvl.rev else (lo, hi)
    j_l, off_l = lvl.router.route(p_lo)
    j_r, off_r = lvl.router.route(p_hi - 1)
    if j_l == j_r:
        phys = _query_anode_range(lvl.digit[j_l], off_l, off_r + 1, am)
    else:
        left_p = _query_anode_range(lvl.digit[j_l], off_l, lvl.digit[j_l].dual.size, am)
        mid_p = lvl.router.range_summary(j_l + 1, j_r, am)
        right_p = _query_anode_range(lvl.digit[j_r], 0, off_r + 1, am)
        phys = am.dual_combine(am.dual_combine(left_p, mid_p), right_p)
    return am.dual_apply_tag(lvl.rev, lvl.act, phys)


def _query_spine_range(spine: Any, lo: int, hi: int, am: ActedMonoid[Any, Any, Any]) -> DualSummary[Any]:
    if lo >= hi or isinstance(spine, _SEmpty):
        return am.dual_id()
    tot = _sm(spine, am)[1]
    if lo == 0 and hi == tot.size:
        return tot
    lp, lvl_l, r_after = _s_split_size(lo, 0, spine, am)
    l_off = lo - _sm(lp, am)[1].size
    if l_off + (hi - lo) <= lvl_l.dual.size:
        return _query_level_range(lvl_l, l_off, l_off + (hi - lo), am)
    left_p = _query_level_range(lvl_l, l_off, lvl_l.dual.size, am)
    rem_hi = (hi - lo) - (lvl_l.dual.size - l_off)
    mid_sp, lvl_r, _ = _s_split_size(rem_hi - 1, 0, r_after, am)
    mid_p = _sm(mid_sp, am)[1]
    r_end = rem_hi - mid_p.size
    right_p = _query_level_range(lvl_r, 0, r_end, am)
    return am.dual_combine(am.dual_combine(left_p, mid_p), right_p)


def _query_buf_range(buf: Any, lo: int, hi: int, am: ActedMonoid[Any, Any, Any]) -> DualSummary[Any]:
    if lo >= hi or isinstance(buf, _SEmpty):
        return am.dual_id()
    tot = _sm(buf, am)[1]
    if lo == 0 and hi == tot.size:
        return tot
    _, x_l, r_after = _s_split_size(lo, 0, buf, am)
    if hi == lo + 1:
        return x_l.dual
    rem = hi - lo - 1
    mid_sp, x_r, _ = _s_split_size(rem - 1, 0, r_after, am)
    return am.dual_combine(am.dual_combine(x_l.dual, _sm(mid_sp, am)[1]), x_r.dual)


def _query_anode_range(nd: Any, lo: int, hi: int, am: ActedMonoid[Any, Any, Any]) -> DualSummary[Any]:
    if lo >= hi:
        return am.dual_id()
    sz = nd.dual.size
    if lo == 0 and hi == sz:
        return nd.dual
    if isinstance(nd, _ALeaf):
        return nd.dual
    p_lo, p_hi = (sz - hi, sz - lo) if nd.rev else (lo, hi)
    if isinstance(nd, _ABranch):
        j_l, off_l = nd.router.route(p_lo)
        j_r, off_r = nd.router.route(p_hi - 1)
        if j_l == j_r:
            phys = _query_anode_range(nd.children[j_l], off_l, off_r + 1, am)
        else:
            left_p = _query_anode_range(nd.children[j_l], off_l, nd.children[j_l].dual.size, am)
            mid_p = nd.router.range_summary(j_l + 1, j_r, am)
            right_p = _query_anode_range(nd.children[j_r], 0, off_r + 1, am)
            phys = am.dual_combine(am.dual_combine(left_p, mid_p), right_p)
    else:
        assert isinstance(nd, _ACompound)
        r_sz = _sm(nd.r_spine, am)[1].size
        if p_hi <= r_sz:
            phys = _query_spine_range(nd.r_spine, p_lo, p_hi, am)
        elif p_lo >= r_sz:
            phys = _query_spine_range(nd.l_spine, p_lo - r_sz, p_hi - r_sz, am)
        else:
            p1 = _query_spine_range(nd.r_spine, p_lo, r_sz, am)
            p2 = _query_spine_range(nd.l_spine, 0, p_hi - r_sz, am)
            phys = am.dual_combine(p1, p2)
    return am.dual_apply_tag(nd.rev, nd.act, phys)


# ============================================================================
# Part 5: Public API — LogLogFusionDeque (with O(1) buffers & full split_at!)
# ============================================================================

class LogLogFusionDeque(Generic[T, M, A]):
    """Parametric Buffered Acted Fusion-Spine Deque (default B=4 -> single-u64 SWAR)."""

    __slots__ = ("_front", "_l", "_top", "_top_router", "_top_rev", "_top_act", "_r", "_back", "_h", "_B", "_am", "_dual")

    def __init__(
        self,
        front: Any,
        l_spine: Any,
        top: Tuple[Any, ...],
        r_spine: Any,
        back: Any,
        height: int,
        B: int,
        am: ActedMonoid[T, M, A],
        top_rev: bool = False,
        top_act: Any = None,
    ) -> None:
        self._front = front
        self._l = l_spine
        self._top = top
        self._r = r_spine
        self._back = back
        self._h = height
        self._B = B
        self._am = am
        self._top_rev = top_rev
        self._top_act = am.a_id if top_act is None else top_act

        if not top:
            self._top_router: Optional[FusionRangeNode[M]] = None
            t_dual = am.dual_id()
        else:
            sums = [nd.dual for nd in top]
            self._top_router = FusionRangeNode.build(sums, am)
            t_dual = am.dual_apply_tag(self._top_rev, self._top_act, self._top_router.pref[-1])

        d_core = am.dual_combine(am.dual_combine(_sm(l_spine, am)[1], t_dual), _sm(r_spine, am)[1])
        self._dual = am.dual_combine(am.dual_combine(_sm(front, am)[1], d_core), _sm(back, am)[1])

    @classmethod
    def empty(cls, am: ActedMonoid[T, M, A], B: int = 4) -> LogLogFusionDeque[T, M, A]:
        return cls(_S_EMPTY, _S_EMPTY, (), _S_EMPTY, _S_EMPTY, 0, max(4, B), am)

    @staticmethod
    def _peel_left_spine(nd: Any, am: ActedMonoid[T, M, A]) -> Any:
        ch = _unpack_anode(nd, am)
        if nd.rank == 2:
            return _s_push_r(_S_EMPTY, _make_alevel(1, ch, am), am)
        sub_l = LogLogFusionDeque._peel_left_spine(ch[0], am)
        return _s_push_r(sub_l, _make_alevel(nd.rank - 1, ch[1:], am), am)

    @staticmethod
    def _peel_right_spine(nd: Any, am: ActedMonoid[T, M, A]) -> Any:
        ch = _unpack_anode(nd, am)
        if nd.rank == 2:
            return _s_push_l(_S_EMPTY, _make_alevel(1, ch, am), am)
        sub_r = LogLogFusionDeque._peel_right_spine(ch[-1], am)
        return _s_push_l(sub_r, _make_alevel(nd.rank - 1, ch[:-1], am), am)

    @classmethod
    def from_nodes(cls, rank: int, nodes: Tuple[Any, ...], B: int, am: ActedMonoid[T, M, A]) -> LogLogFusionDeque[T, M, A]:
        """Build a valid LogLogFusionDeque from nodes of uniform rank preserving len(spine) == h - 1."""
        if not nodes:
            return cls.empty(am, B)
        if rank == 0:
            if len(nodes) <= 2 * B:
                return cls(_s_from_d(nodes, False, am), _S_EMPTY, (), _S_EMPTY, _S_EMPTY, 0, B, am)
            brs = tuple(_group_anodes(1, nodes, B, am))
            return cls.from_nodes(1, brs, B, am)
        if rank == 1:
            if len(nodes) <= 2 * B:
                return cls(_S_EMPTY, _S_EMPTY, nodes, _S_EMPTY, _S_EMPTY, 1, B, am)
            ld, mid, rd = _split_regrow_a(1, nodes, B, am)
            return cls(_S_EMPTY, _s_push_l(_S_EMPTY, ld, am), tuple(_group_anodes(2, mid, B, am)), _s_push_l(_S_EMPTY, rd, am), _S_EMPTY, 2, B, am)
        if len(nodes) == 1:
            return cls.from_nodes(rank - 1, _unpack_anode(nodes[0], am), B, am)
        if len(nodes) == 2:
            return cls.from_nodes(rank - 1, _unpack_anode(nodes[0], am) + _unpack_anode(nodes[1], am), B, am)
        l_sp = cls._peel_left_spine(nodes[0], am)
        r_sp = cls._peel_right_spine(nodes[-1], am)
        mid_top = nodes[1:-1]
        if len(mid_top) <= 2 * B:
            return cls(_S_EMPTY, l_sp, mid_top, r_sp, _S_EMPTY, rank, B, am)
        ld, mid, rd = _split_regrow_a(rank, mid_top, B, am)
        return cls(_S_EMPTY, _s_push_r(l_sp, ld, am), tuple(_group_anodes(rank + 1, mid, B, am)), _s_push_l(r_sp, rd, am), _S_EMPTY, rank + 1, B, am)

    def __len__(self) -> int:
        return self._dual.size

    def height(self) -> int:
        return self._h

    def _materialize_top(self) -> Tuple[Any, ...]:
        if not self._top or (not self._top_rev and self._top_act == self._am.a_id):
            return self._top
        ch = self._top[::-1] if self._top_rev else self._top
        return tuple(_apply_node_tag(c, self._top_rev, self._top_act, self._am) for c in ch)

    # ---- O(1) Global Operations --------------------------------------------

    def measure_all(self) -> M:
        return self._dual.fwd

    def dual_summary(self) -> DualSummary[M]:
        return self._dual

    def reverse(self) -> LogLogFusionDeque[T, M, A]:
        """O(1) worst-case persistent reversal!"""
        am = self._am
        nf = _s_apply_tag(self._back, True, am.a_id, am)
        nb = _s_apply_tag(self._front, True, am.a_id, am)
        nl = _s_apply_tag(self._r, True, am.a_id, am)
        nr = _s_apply_tag(self._l, True, am.a_id, am)
        return LogLogFusionDeque(nf, nl, self._top, nr, nb, self._h, self._B, am, not self._top_rev, self._top_act)

    def apply_all(self, act: A) -> LogLogFusionDeque[T, M, A]:
        """O(1) worst-case persistent global monoid action!"""
        am = self._am
        if act == am.a_id:
            return self
        nf = _s_apply_tag(self._front, False, act, am)
        nb = _s_apply_tag(self._back, False, act, am)
        nl = _s_apply_tag(self._l, False, act, am)
        nr = _s_apply_tag(self._r, False, act, am)
        tr, ta = am.tag_compose(False, act, self._top_rev, self._top_act)
        return LogLogFusionDeque(nf, nl, self._top, nr, nb, self._h, self._B, am, tr, ta)

    def equals_by_summary(self, other: LogLogFusionDeque[T, M, A]) -> bool:
        return self._dual.size == other._dual.size and self._dual.fwd == other._dual.fwd

    # ---- O(1) Amortized Persistent Push / Pop via 2-3 Finger Buffers -------

    def push_left(self, x: T) -> LogLogFusionDeque[T, M, A]:
        am, B = self._am, self._B
        leaf = _ALeaf(0, am.dual_elem(x), x)
        nf = _s_push_l(self._front, leaf, am)
        if _sm(nf, am)[1].size <= 2 * B:
            return LogLogFusionDeque(nf, self._l, self._top, self._r, self._back, self._h, B, am, self._top_rev, self._top_act)
        # Flush rightmost B leaves of `nf` into a rank-1 _ABranch and push to core (amortized O(1)!)
        keep_f, flush_f = _s_split_levels(nf, B + 1, am)
        flush_leaves = tuple(_s_to_list(flush_f, am))
        br = _make_abranch(1, flush_leaves, am)
        nl, nt, nr, nh = _core_push_l_high(self._l, self._materialize_top(), self._r, self._h, br, B, am)
        return LogLogFusionDeque(keep_f, nl, nt, nr, self._back, nh, B, am)

    def push_right(self, x: T) -> LogLogFusionDeque[T, M, A]:
        am, B = self._am, self._B
        leaf = _ALeaf(0, am.dual_elem(x), x)
        nb = _s_push_r(self._back, leaf, am)
        if _sm(nb, am)[1].size <= 2 * B:
            return LogLogFusionDeque(self._front, self._l, self._top, self._r, nb, self._h, B, am, self._top_rev, self._top_act)
        flush_b, keep_b = _s_split_levels(nb, B, am)
        flush_leaves = tuple(_s_to_list(flush_b, am))
        br = _make_abranch(1, flush_leaves, am)
        nl, nt, nr, nh = _core_push_r_high(self._l, self._materialize_top(), self._r, self._h, br, B, am)
        return LogLogFusionDeque(self._front, nl, nt, nr, keep_b, nh, B, am)

    def pop_left(self) -> Tuple[T, LogLogFusionDeque[T, M, A]]:
        if self._dual.size == 0:
            raise IndexError("pop_left on empty LogLogFusionDeque")
        am, B = self._am, self._B
        if not isinstance(self._front, _SEmpty):
            leaf, nf = _s_pop_l(self._front, am)
            return leaf.value, LogLogFusionDeque(nf, self._l, self._top, self._r, self._back, self._h, B, am, self._top_rev, self._top_act)
        if self._h > 0:
            br, nl, nt, nr, nh = _core_pop_l_high(self._l, self._materialize_top(), self._r, self._h, B, am)
            leaves = _unpack_anode(br, am)
            nf = _s_from_d(leaves[1:], False, am)
            return leaves[0].value, LogLogFusionDeque(nf, nl, nt, nr, self._back, nh, B, am)
        leaf, nb = _s_pop_l(self._back, am)
        return leaf.value, LogLogFusionDeque(_S_EMPTY, _S_EMPTY, (), _S_EMPTY, nb, 0, B, am)

    def pop_right(self) -> Tuple[LogLogFusionDeque[T, M, A], T]:
        if self._dual.size == 0:
            raise IndexError("pop_right on empty LogLogFusionDeque")
        am, B = self._am, self._B
        if not isinstance(self._back, _SEmpty):
            nb, leaf = _s_pop_r(self._back, am)
            return LogLogFusionDeque(self._front, self._l, self._top, self._r, nb, self._h, B, am, self._top_rev, self._top_act), leaf.value
        if self._h > 0:
            nl, nt, nr, nh, br = _core_pop_r_high(self._l, self._materialize_top(), self._r, self._h, B, am)
            leaves = _unpack_anode(br, am)
            nb = _s_from_d(leaves[:-1], False, am)
            return LogLogFusionDeque(self._front, nl, nt, nr, nb, nh, B, am), leaves[-1].value
        nf, leaf = _s_pop_r(self._front, am)
        return LogLogFusionDeque(nf, _S_EMPTY, (), _S_EMPTY, _S_EMPTY, 0, B, am), leaf.value

    # ---- O(B + log log n) = O(log log n) Amortized Persistent Concat -------

    @staticmethod
    def _concat_cores(
        l1: Any, top1: Tuple[Any, ...], r1: Any, h1: int,
        l2: Any, top2: Tuple[Any, ...], r2: Any, h2: int,
        B: int, am: ActedMonoid[Any, Any, Any],
    ) -> Tuple[Any, Tuple[Any, ...], Any, int]:
        if h1 == 0:
            return l2, top2, r2, h2
        if h2 == 0:
            return l1, top1, r1, h1
        max_d = 2 * B
        if h1 == h2:
            mid_nodes: List[Any] = list(top1)
            if h1 > 1:
                mid_nodes.append(_make_acompound(h1, r1, l2, am))
            mid_nodes.extend(top2)
            comb = tuple(mid_nodes)
            if len(comb) <= max_d:
                return l1, comb, r2, h1
            ld, mid, rd = _split_regrow_a(h1, comb, B, am)
            return _s_push_r(l1, ld, am), tuple(_group_anodes(h1 + 1, mid, B, am)), _s_push_l(r2, rd, am), h1 + 1
        if h1 < h2:
            l2_low, l2_high = _s_split_levels(l2, h1 - 1, am)
            push_list: List[Any] = list(top1)
            if h1 > 1:
                push_list.append(_make_acompound(h1, r1, l2_low, am))
            cur_lh, cur_top, cur_r, cur_h = l2_high, top2, r2, h2
            for nd in reversed(push_list):
                cur_lh, cur_top, cur_r, cur_h = _core_push_l_high(cur_lh, cur_top, cur_r, cur_h, nd, B, am)
            return _s_concat(l1, cur_lh, am), cur_top, cur_r, cur_h
        r1_high, r1_low = _s_split_levels(r1, h1 - h2, am)
        push_list = []
        if h2 > 1:
            push_list.append(_make_acompound(h2, r1_low, l2, am))
        push_list.extend(top2)
        cur_l, cur_top, cur_rh, cur_h = l1, top1, r1_high, h1
        for nd in push_list:
            cur_l, cur_top, cur_rh, cur_h = _core_push_r_high(cur_l, cur_top, cur_rh, cur_h, nd, B, am)
        return cur_l, cur_top, _s_concat(cur_rh, r2, am), cur_h

    @staticmethod
    def concat(left: LogLogFusionDeque[T, M, A], right: LogLogFusionDeque[T, M, A]) -> LogLogFusionDeque[T, M, A]:
        if len(left) == 0:
            return right
        if len(right) == 0:
            return left
        am, B = left._am, left._B
        # If both cores are empty, simply combine buffers in O(B)
        if left._h == 0 and right._h == 0:
            all_buf = _s_concat(_s_concat(left._front, left._back, am), _s_concat(right._front, right._back, am), am)
            sz = _sm(all_buf, am)[1].size
            if sz <= 2 * B:
                return LogLogFusionDeque(all_buf, _S_EMPTY, (), _S_EMPTY, _S_EMPTY, 0, B, am)
            if sz <= 4 * B:
                nf, nb = _s_split_levels(all_buf, sz // 2, am)
                return LogLogFusionDeque(nf, _S_EMPTY, (), _S_EMPTY, nb, 0, B, am)
            # Pack middle leaves into rank-1 branches
            f_part, rest = _s_split_levels(all_buf, B, am)
            m_part, b_part = _s_split_levels(rest, _sm(rest, am)[1].size - B, am)
            brs = tuple(_group_anodes(1, _s_to_list(m_part, am), B, am))
            return LogLogFusionDeque(f_part, _S_EMPTY, brs, _S_EMPTY, b_part, 1, B, am)

        # Pack the seam buffers (left._back + right._front) into rank-1 branches in O(B)
        seam_leaves = _s_to_list(left._back, am) + _s_to_list(right._front, am)
        l1, t1, r1, h1 = left._l, left._materialize_top(), left._r, left._h
        l2, t2, r2, h2 = right._l, right._materialize_top(), right._r, right._h

        if seam_leaves:
            if len(seam_leaves) < (B // 2):
                # Merge with a neighbor branch if possible so every branch keeps >= B//2 leaves
                if h1 > 0:
                    l1, t1, r1, h1, br = _core_pop_r_high(l1, t1, r1, h1, B, am)
                    seam_leaves = list(_unpack_anode(br, am)) + seam_leaves
                elif h2 > 0:
                    br, l2, t2, r2, h2 = _core_pop_l_high(l2, t2, r2, h2, B, am)
                    seam_leaves = seam_leaves + list(_unpack_anode(br, am))
            for br in _group_anodes(1, seam_leaves, B, am):
                l1, t1, r1, h1 = _core_push_r_high(l1, t1, r1, h1, br, B, am)

        nl, nt, nr, nh = LogLogFusionDeque._concat_cores(l1, t1, r1, h1, l2, t2, r2, h2, B, am)
        return LogLogFusionDeque(left._front, nl, nt, nr, right._back, nh, B, am)

    # ---- O(log n / log B) = O(log n / log log log n) Indexing & Range Query -

    def __getitem__(self, idx: int) -> T:
        if idx < 0:
            idx += self._dual.size
        if idx < 0 or idx >= self._dual.size:
            raise IndexError(f"Index {idx} out of bounds for size {self._dual.size}")
        am = self._am

        f_sz = _sm(self._front, am)[1].size
        if idx < f_sz:
            _, leaf, _ = _s_split_size(idx, 0, self._front, am)
            return leaf.value
        rem = idx - f_sz

        l_sz = _sm(self._l, am)[1].size
        if rem < l_sz:
            lp, lvl, _ = _s_split_size(rem, 0, self._l, am)
            return _index_level(lvl, rem - _sm(lp, am)[1].size, False, am.a_id, am)
        rem -= l_sz

        t_sz = self._top_router.keys[-1] if self._top_router else 0
        if rem < t_sz:
            assert self._top_router is not None
            p_rem = (t_sz - 1) - rem if self._top_rev else rem
            j, off = self._top_router.route(p_rem)
            child = self._top[j]
            c_idx = (child.dual.size - 1) - off if self._top_rev else off
            return _index_anode(c_idx, child, self._top_rev, self._top_act, am)
        rem -= t_sz

        r_sz = _sm(self._r, am)[1].size
        if rem < r_sz:
            lp, lvl, _ = _s_split_size(rem, 0, self._r, am)
            return _index_level(lvl, rem - _sm(lp, am)[1].size, False, am.a_id, am)
        rem -= r_sz

        _, leaf, _ = _s_split_size(rem, 0, self._back, am)
        return leaf.value

    def query_range_dual(self, lo: int, hi: int) -> DualSummary[M]:
        am = self._am
        lo = max(0, lo)
        hi = min(self._dual.size, hi)
        if lo >= hi:
            return am.dual_id()
        if lo == 0 and hi == self._dual.size:
            return self._dual

        f_sz = _sm(self._front, am)[1].size
        l_sz = _sm(self._l, am)[1].size
        t_sz = self._top_router.keys[-1] if self._top_router else 0
        r_sz = _sm(self._r, am)[1].size
        b1 = f_sz
        b2 = b1 + l_sz
        b3 = b2 + t_sz
        b4 = b3 + r_sz

        acc = am.dual_id()
        if lo < b1:
            acc = am.dual_combine(acc, _query_buf_range(self._front, lo, min(hi, b1), am))
        if l_sz > 0 and lo < b2 and hi > b1:
            acc = am.dual_combine(acc, _query_spine_range(self._l, max(0, lo - b1), min(l_sz, hi - b1), am))
        if t_sz > 0 and lo < b3 and hi > b2:
            assert self._top_router is not None
            t_lo, t_hi = max(0, lo - b2), min(t_sz, hi - b2)
            p_lo, p_hi = (t_sz - t_hi, t_sz - t_lo) if self._top_rev else (t_lo, t_hi)
            j_l, off_l = self._top_router.route(p_lo)
            j_r, off_r = self._top_router.route(p_hi - 1)
            if j_l == j_r:
                phys = _query_anode_range(self._top[j_l], off_l, off_r + 1, am)
            else:
                p1 = _query_anode_range(self._top[j_l], off_l, self._top[j_l].dual.size, am)
                p2 = self._top_router.range_summary(j_l + 1, j_r, am)
                p3 = _query_anode_range(self._top[j_r], 0, off_r + 1, am)
                phys = am.dual_combine(am.dual_combine(p1, p2), p3)
            acc = am.dual_combine(acc, am.dual_apply_tag(self._top_rev, self._top_act, phys))
        if r_sz > 0 and lo < b4 and hi > b3:
            acc = am.dual_combine(acc, _query_spine_range(self._r, max(0, lo - b3), min(r_sz, hi - b3), am))
        if hi > b4:
            acc = am.dual_combine(acc, _query_buf_range(self._back, max(0, lo - b4), hi - b4, am))
        return acc

    def query_range(self, lo: int, hi: int) -> M:
        return self.query_range_dual(lo, hi).fwd

    def is_palindrome(self, lo: int, hi: int) -> bool:
        d = self.query_range_dual(lo, hi)
        return d.fwd == d.rev

    def substring_equals(self, l1: int, r1: int, other: LogLogFusionDeque[T, M, A], l2: int, r2: int) -> bool:
        if (r1 - l1) != (r2 - l2):
            return False
        return self.query_range(l1, r1) == other.query_range(l2, r2)

    # ---- O(B log n / log B) = O(log n * log log n / log log log n) Split & Range Edits ----

    @staticmethod
    def _spine_to_deque(spine: Any, B: int, am: ActedMonoid[T, M, A]) -> LogLogFusionDeque[T, M, A]:
        """Convert a partial spine fragment of levels into a valid LogLogFusionDeque in O(B * len(spine))."""
        if isinstance(spine, _SEmpty):
            return LogLogFusionDeque.empty(am, B)
        res = LogLogFusionDeque.empty(am, B)
        for lvl in _s_to_list(spine, am):
            d_lvl = LogLogFusionDeque.from_nodes(lvl.rank, _materialize_level_digit(lvl, am), B, am)
            res = LogLogFusionDeque.concat(res, d_lvl)
        return res

    @staticmethod
    def _split_anode(nd: Any, idx: int, B: int, am: ActedMonoid[T, M, A]) -> Tuple[LogLogFusionDeque[T, M, A], LogLogFusionDeque[T, M, A]]:
        sz = nd.dual.size
        if idx <= 0:
            return LogLogFusionDeque.empty(am, B), LogLogFusionDeque.from_nodes(nd.rank, (nd,), B, am)
        if idx >= sz:
            return LogLogFusionDeque.from_nodes(nd.rank, (nd,), B, am), LogLogFusionDeque.empty(am, B)
        if isinstance(nd, _ALeaf):
            return LogLogFusionDeque.empty(am, B), LogLogFusionDeque.from_nodes(0, (nd,), B, am)

        # Split physical coordinates, then re-attach (nd.rev, nd.act) in O(1)!
        p_idx = sz - idx if nd.rev else idx
        if isinstance(nd, _ABranch):
            j, off = nd.router.route(p_idx)
            c_left, c_right = LogLogFusionDeque._split_anode(nd.children[j], off, B, am)
            p_l = LogLogFusionDeque.concat(
                LogLogFusionDeque.from_nodes(nd.rank - 1, nd.children[:j], B, am),
                c_left,
            )
            p_r = LogLogFusionDeque.concat(
                c_right,
                LogLogFusionDeque.from_nodes(nd.rank - 1, nd.children[j + 1:], B, am),
            )
        else:
            assert isinstance(nd, _ACompound)
            r_sz = _sm(nd.r_spine, am)[1].size
            if p_idx <= r_sz:
                r_l, r_r = LogLogFusionDeque._split_spine(nd.r_spine, p_idx, B, am)
                p_l = r_l
                p_r = LogLogFusionDeque.concat(r_r, LogLogFusionDeque._spine_to_deque(nd.l_spine, B, am))
            else:
                l_l, l_r = LogLogFusionDeque._split_spine(nd.l_spine, p_idx - r_sz, B, am)
                p_l = LogLogFusionDeque.concat(LogLogFusionDeque._spine_to_deque(nd.r_spine, B, am), l_l)
                p_r = l_r

        if nd.rev:
            return p_r.reverse().apply_all(nd.act), p_l.reverse().apply_all(nd.act)
        return p_l.apply_all(nd.act), p_r.apply_all(nd.act)

    @staticmethod
    def _split_level(lvl: _ALevel, idx: int, B: int, am: ActedMonoid[T, M, A]) -> Tuple[LogLogFusionDeque[T, M, A], LogLogFusionDeque[T, M, A]]:
        sz = lvl.dual.size
        if idx <= 0:
            return LogLogFusionDeque.empty(am, B), LogLogFusionDeque.from_nodes(lvl.rank, _materialize_level_digit(lvl, am), B, am)
        if idx >= sz:
            return LogLogFusionDeque.from_nodes(lvl.rank, _materialize_level_digit(lvl, am), B, am), LogLogFusionDeque.empty(am, B)
        p_idx = sz - idx if lvl.rev else idx
        j, off = lvl.router.route(p_idx)
        c_left, c_right = LogLogFusionDeque._split_anode(lvl.digit[j], off, B, am)
        p_l = LogLogFusionDeque.concat(LogLogFusionDeque.from_nodes(lvl.rank, lvl.digit[:j], B, am), c_left)
        p_r = LogLogFusionDeque.concat(c_right, LogLogFusionDeque.from_nodes(lvl.rank, lvl.digit[j + 1:], B, am))
        if lvl.rev:
            return p_r.reverse().apply_all(lvl.act), p_l.reverse().apply_all(lvl.act)
        return p_l.apply_all(lvl.act), p_r.apply_all(lvl.act)

    @staticmethod
    def _split_spine(spine: Any, idx: int, B: int, am: ActedMonoid[T, M, A]) -> Tuple[LogLogFusionDeque[T, M, A], LogLogFusionDeque[T, M, A]]:
        sz = _sm(spine, am)[1].size
        if idx <= 0:
            return LogLogFusionDeque.empty(am, B), LogLogFusionDeque._spine_to_deque(spine, B, am)
        if idx >= sz:
            return LogLogFusionDeque._spine_to_deque(spine, B, am), LogLogFusionDeque.empty(am, B)
        lp, lvl, rp = _s_split_size(idx, 0, spine, am)
        off = idx - _sm(lp, am)[1].size
        m_l, m_r = LogLogFusionDeque._split_level(lvl, off, B, am)
        left_d = LogLogFusionDeque.concat(LogLogFusionDeque._spine_to_deque(lp, B, am), m_l)
        right_d = LogLogFusionDeque.concat(m_r, LogLogFusionDeque._spine_to_deque(rp, B, am))
        return left_d, right_d

    def split_at(self, idx: int) -> Tuple[LogLogFusionDeque[T, M, A], LogLogFusionDeque[T, M, A]]:
        """Persistent split at index `idx` in O(B log n / log B) = O(log n * log log n / log log log n) w.c."""
        am, B = self._am, self._B
        if idx <= 0:
            return LogLogFusionDeque.empty(am, B), self
        if idx >= self._dual.size:
            return self, LogLogFusionDeque.empty(am, B)

        f_sz = _sm(self._front, am)[1].size
        l_sz = _sm(self._l, am)[1].size
        t_sz = self._top_router.keys[-1] if self._top_router else 0
        r_sz = _sm(self._r, am)[1].size

        if idx <= f_sz:
            lf, rf = _s_split_levels(self._front, idx, am)
            return (
                LogLogFusionDeque(lf, _S_EMPTY, (), _S_EMPTY, _S_EMPTY, 0, B, am),
                LogLogFusionDeque(rf, self._l, self._top, self._r, self._back, self._h, B, am, self._top_rev, self._top_act),
            )
        rem = idx - f_sz

        d_front = LogLogFusionDeque(self._front, _S_EMPTY, (), _S_EMPTY, _S_EMPTY, 0, B, am)
        d_back = LogLogFusionDeque(_S_EMPTY, _S_EMPTY, (), _S_EMPTY, self._back, 0, B, am)
        d_top = LogLogFusionDeque.from_nodes(self._h, self._materialize_top(), B, am) if self._top else LogLogFusionDeque.empty(am, B)

        if rem <= l_sz:
            ll, lr = LogLogFusionDeque._split_spine(self._l, rem, B, am)
            left_res = LogLogFusionDeque.concat(d_front, ll)
            right_res = LogLogFusionDeque.concat(
                LogLogFusionDeque.concat(lr, d_top),
                LogLogFusionDeque.concat(LogLogFusionDeque._spine_to_deque(self._r, B, am), d_back),
            )
            return left_res, right_res
        rem -= l_sz

        if rem <= t_sz:
            assert self._top_router is not None
            p_rem = t_sz - rem if self._top_rev else rem
            if p_rem == 0:
                tl, tr = LogLogFusionDeque.empty(am, B), LogLogFusionDeque.from_nodes(self._h, self._top, B, am)
            elif p_rem == t_sz:
                tl, tr = LogLogFusionDeque.from_nodes(self._h, self._top, B, am), LogLogFusionDeque.empty(am, B)
            else:
                j, off = self._top_router.route(p_rem)
                cl, cr = LogLogFusionDeque._split_anode(self._top[j], off, B, am)
                tl = LogLogFusionDeque.concat(LogLogFusionDeque.from_nodes(self._h, self._top[:j], B, am), cl)
                tr = LogLogFusionDeque.concat(cr, LogLogFusionDeque.from_nodes(self._h, self._top[j + 1:], B, am))
            if self._top_rev:
                tl, tr = tr.reverse().apply_all(self._top_act), tl.reverse().apply_all(self._top_act)
            else:
                tl, tr = tl.apply_all(self._top_act), tr.apply_all(self._top_act)
            left_res = LogLogFusionDeque.concat(
                LogLogFusionDeque.concat(d_front, LogLogFusionDeque._spine_to_deque(self._l, B, am)),
                tl,
            )
            right_res = LogLogFusionDeque.concat(
                tr,
                LogLogFusionDeque.concat(LogLogFusionDeque._spine_to_deque(self._r, B, am), d_back),
            )
            return left_res, right_res
        rem -= t_sz

        if rem <= r_sz:
            rl, rr = LogLogFusionDeque._split_spine(self._r, rem, B, am)
            left_res = LogLogFusionDeque.concat(
                LogLogFusionDeque.concat(d_front, LogLogFusionDeque._spine_to_deque(self._l, B, am)),
                LogLogFusionDeque.concat(d_top, rl),
            )
            right_res = LogLogFusionDeque.concat(rr, d_back)
            return left_res, right_res
        rem -= r_sz

        lb, rb = _s_split_levels(self._back, rem, am)
        return (
            LogLogFusionDeque(self._front, self._l, self._top, self._r, lb, self._h, B, am, self._top_rev, self._top_act),
            LogLogFusionDeque(_S_EMPTY, _S_EMPTY, (), _S_EMPTY, rb, 0, B, am),
        )

    def apply_range(self, lo: int, hi: int, act: A) -> LogLogFusionDeque[T, M, A]:
        """Apply monoid action `act` to range `[lo, hi)` persistently."""
        lo, hi = max(0, lo), min(self._dual.size, hi)
        if lo >= hi or act == self._am.a_id:
            return self
        d_l, d_rest = self.split_at(lo)
        d_m, d_r = d_rest.split_at(hi - lo)
        return LogLogFusionDeque.concat(LogLogFusionDeque.concat(d_l, d_m.apply_all(act)), d_r)

    def reverse_range(self, lo: int, hi: int) -> LogLogFusionDeque[T, M, A]:
        """Reverse subrange `[lo, hi)` persistently."""
        lo, hi = max(0, lo), min(self._dual.size, hi)
        if hi - lo <= 1:
            return self
        d_l, d_rest = self.split_at(lo)
        d_m, d_r = d_rest.split_at(hi - lo)
        return LogLogFusionDeque.concat(LogLogFusionDeque.concat(d_l, d_m.reverse()), d_r)

    def to_list(self) -> List[T]:
        out: List[T] = []
        am = self._am

        def emit(nd: Any, rev: bool, act: Any) -> None:
            if isinstance(nd, _ALeaf):
                out.append(am.a_apply_elem(act, nd.value))
                return
            nr, na = am.tag_compose(rev, act, nd.rev, nd.act)
            if isinstance(nd, _ABranch):
                chs = nd.children[::-1] if nr else nd.children
                for c in chs:
                    emit(c, nr, na)
            else:
                assert isinstance(nd, _ACompound)
                if not nr:
                    for lvl in _s_to_list(nd.r_spine, am):
                        for c in _materialize_level_digit(lvl, am):
                            emit(c, False, na)
                    for lvl in _s_to_list(nd.l_spine, am):
                        for c in _materialize_level_digit(lvl, am):
                            emit(c, False, na)
                else:
                    for lvl in reversed(_s_to_list(nd.l_spine, am)):
                        for c in reversed(_materialize_level_digit(lvl, am)):
                            emit(c, True, na)
                    for lvl in reversed(_s_to_list(nd.r_spine, am)):
                        for c in reversed(_materialize_level_digit(lvl, am)):
                            emit(c, True, na)

        for lf in _s_to_list(self._front, am):
            out.append(lf.value)
        for lvl in _s_to_list(self._l, am):
            for nd in _materialize_level_digit(lvl, am):
                emit(nd, False, am.a_id)
        for nd in self._materialize_top():
            emit(nd, False, am.a_id)
        for lvl in _s_to_list(self._r, am):
            for nd in _materialize_level_digit(lvl, am):
                emit(nd, False, am.a_id)
        for lf in _s_to_list(self._back, am):
            out.append(lf.value)
        return out
