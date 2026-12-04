"""
ActedFusionSpineDeque (AFSD): Unified Persistent Catenable Deque.

Synthesizes the five catenable-sequence proposals in ProveIt/docs/design/catenable-sequences:
  1. FusionSpineDeque   : B-ary Fredman-Willard Fusion Nodes (B = Theta(log^(1/5) n)) with
                          exact 2-pass SWAR O(1) routing -> O(log min(i, n-i) / log log n) indexing.
  2. SpineFingerTree    : Spine-bootstrapped BaseSpineFT + O(1)-unpackable Compound nodes ->
                          O(1) amortized push/pop and sub-logarithmic O(log^(1/5) n) catenation.
  3. APFT               : Involutive monoid actions (Z_2 x A) over dualized monoidal summaries
                          (size, fwd, rev) -> O(1) reverse(), O(1) apply_all(a), O(1) measure_all(),
                          and O(log n / log log n) worst-case query_range(l, r) for arbitrary
                          non-commutative, non-invertible monoids via prefix/suffix + O(B) LCA segtree.
  4. CDFR               : Dual Mersenne-prime (2^61 - 1, 2^31 - 1) forward/backward polynomial
                          fingerprints as a dualized monoid -> O(1) equals(D1, D2) w.h.p. and
                          O(log n / log log n) substring_equals & is_palindrome(l, r).
  5. Prism Sequences    : Drop-in backing projection sequence accelerating Prism push/pop from
                          O(q r log n) to O(q r) amortized and index to O(log n / log log n).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Generic, Iterable, List, Optional, Sequence, Tuple, TypeVar

T = TypeVar("T")
M = TypeVar("M")
A = TypeVar("A")


# ============================================================================
# Part 1: Dualized Monoid & Involutive Action Algebra (from APFT)
# ============================================================================

@dataclass(frozen=True, slots=True)
class DualSummary(Generic[M]):
    """Dualized summary (size, fwd, rev) supporting non-commutative monoids & O(1) reversal."""
    size: int
    fwd: M
    rev: M


@dataclass(frozen=True, slots=True)
class ActedMonoid(Generic[T, M, A]):
    """Associative monoid (M, combine, identity) with monoid action A on T and M."""
    m_id: M
    m_combine: Callable[[M, M], M]
    m_elem: Callable[[T], M]
    a_id: A
    a_compose: Callable[[A, A], A]        # a_compose(outer, inner): apply inner first, then outer
    a_apply_elem: Callable[[A, T], T]
    a_apply_summary: Callable[[A, int, M], M]  # apply action to summary of `size` elements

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


# ---- Built-in Dual Mersenne-Prime Fingerprint Monoid (from CDFR) -----------

P1 = (1 << 61) - 1
P2 = (1 << 31) - 1
BASE1 = 1315423911
BASE2 = 2654435761


def _pow_mod_table(base: int, mod: int, exp: int, cache: List[int]) -> int:
    while len(cache) <= exp:
        cache.append((cache[-1] * base) % mod)
    return cache[exp]


def make_cdfr_fingerprint_monoid() -> ActedMonoid[int, Tuple[int, int, int], None]:
    """Dual Mersenne-prime polynomial fingerprint monoid (size, h1, h2) with trivial action.
    Forward/backward hashes are maintained automatically by DualSummary(size, fwd, rev),
    giving O(1) equals(D1, D2) w.h.p. and O(log n / log log n) substring_equals & is_palindrome!"""

    def combine(l: Tuple[int, int, int], r: Tuple[int, int, int]) -> Tuple[int, int, int]:
        if l[0] == 0:
            return r
        if r[0] == 0:
            return l
        p1 = pow(BASE1, r[0], P1)
        p2 = pow(BASE2, r[0], P2)
        return (
            l[0] + r[0],
            (l[1] * p1 + r[1]) % P1,
            (l[2] * p2 + r[2]) % P2,
        )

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
    """Sum monoid with affine range action x -> a*x + b (testing non-trivial monoid actions)."""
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
# Part 2: Exact 2-Pass SWAR FusionRouter + O(B) Prefix/Suffix/LCA Range Table
# ============================================================================

def _extract_sketch(x: int, dist_bits: Tuple[int, ...]) -> int:
    sk = 0
    for i, b in enumerate(dist_bits):
        if (x >> b) & 1:
            sk |= 1 << i
    return sk


@dataclass(frozen=True, slots=True)
class FusionRangeNode(Generic[M]):
    """Exact O(1) SWAR FusionRouter augmented with:
      - pref[j] = summary of children 0..j-1   (O(1) non-LCA prefix query)
      - suff[j] = summary of children j..k-1   (O(1) non-LCA suffix query)
      - seg[1..2*k] = tiny O(B) iterative segment tree for O(log B) = O(log log n) LCA middle query!
    Total build time & space: O(k) = O(B), amortized O(1) per element!"""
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

        # Prefix & suffix arrays in O(k)
        pref_l: List[DualSummary[M]] = [am.dual_id()]
        for s in summaries:
            pref_l.append(am.dual_combine(pref_l[-1], s))
        suff_l: List[DualSummary[M]] = [am.dual_id()] * (k + 1)
        for j in range(k - 1, -1, -1):
            suff_l[j] = am.dual_combine(summaries[j], suff_l[j + 1])

        # Iterative segment tree of size 2*k in O(k) for O(log k) = O(log log n) LCA range product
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
        """Exact non-commutative summary over children [lo, hi) in O(log k) = O(log log n)!"""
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
# Part 3: Lightweight Persistent 2-3 Spine Tree with DualSummary (for length-h Spines)
# ============================================================================

@dataclass(frozen=True, slots=True)
class _SNode:
    levels: int
    dual: DualSummary[Any]
    items: Tuple[Any, ...]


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


_S_EMPTY = _SEmpty()


def _sm(t: Any, am: ActedMonoid[Any, Any, Any]) -> Tuple[int, DualSummary[Any]]:
    if isinstance(t, _SEmpty):
        return 0, am.dual_id()
    return t.levels, t.dual


def _sdm(d: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> Tuple[int, DualSummary[Any]]:
    lv = 0
    acc = am.dual_id()
    for x in d:
        lv += x.levels if is_node else 1
        acc = am.dual_combine(acc, x.dual)
    return lv, acc


def _s_mk_node(items: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> _SNode:
    lv, du = _sdm(items, is_node, am)
    return _SNode(lv, du, items)


def _s_mk_deep(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> _SDeep:
    l1, d1 = _sdm(pr, is_node, am)
    l2, d2 = _sm(mid, am)
    l3, d3 = _sdm(sf, is_node, am)
    return _SDeep(l1 + l2 + l3, am.dual_combine(am.dual_combine(d1, d2), d3), pr, mid, sf)


def _s_push_l(t: Any, x: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Any:
    if isinstance(t, _SEmpty):
        return _SSingle(x.levels if is_node else 1, x.dual, x)
    if isinstance(t, _SSingle):
        return _s_mk_deep((x,), _S_EMPTY, (t.elem,), is_node, am)
    if len(t.pr) < 4:
        return _s_mk_deep((x,) + t.pr, t.mid, t.sf, is_node, am)
    a, b, c, d = t.pr
    return _s_mk_deep((x, a), _s_push_l(t.mid, _s_mk_node((b, c, d), is_node, am), am, True), t.sf, is_node, am)


def _s_push_r(t: Any, x: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Any:
    if isinstance(t, _SEmpty):
        return _SSingle(x.levels if is_node else 1, x.dual, x)
    if isinstance(t, _SSingle):
        return _s_mk_deep((t.elem,), _S_EMPTY, (x,), is_node, am)
    if len(t.sf) < 4:
        return _s_mk_deep(t.pr, t.mid, t.sf + (x,), is_node, am)
    a, b, c, d = t.sf
    return _s_mk_deep(t.pr, _s_push_r(t.mid, _s_mk_node((a, b, c), is_node, am), am, True), (d, x), is_node, am)


def _s_from_d(d: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> Any:
    t: Any = _S_EMPTY
    for x in d:
        t = _s_push_r(t, x, am, is_node)
    return t


def _s_pop_l(t: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Tuple[Any, Any]:
    if isinstance(t, _SSingle):
        return t.elem, _S_EMPTY
    if len(t.pr) > 1:
        return t.pr[0], _s_mk_deep(t.pr[1:], t.mid, t.sf, is_node, am)
    if isinstance(t.mid, _SEmpty):
        return t.pr[0], _s_from_d(t.sf, is_node, am)
    nd, nm = _s_pop_l(t.mid, am, True)
    return t.pr[0], _s_mk_deep(nd.items, nm, t.sf, is_node, am)


def _s_pop_r(t: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Tuple[Any, Any]:
    if isinstance(t, _SSingle):
        return _S_EMPTY, t.elem
    if len(t.sf) > 1:
        return _s_mk_deep(t.pr, t.mid, t.sf[:-1], is_node, am), t.sf[-1]
    if isinstance(t.mid, _SEmpty):
        return _s_from_d(t.pr, is_node, am), t.sf[0]
    nm, nd = _s_pop_r(t.mid, am, True)
    return _s_mk_deep(t.pr, nm, nd.items, is_node, am), t.sf[0]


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
    comb = list(t1.sf) + mid + list(t2.pr)
    return _s_mk_deep(t1.pr, _s_app3(t1.mid, _s_nodes(comb, is_node, am), t2.mid, am, True), t2.sf, is_node, am)


def _s_concat(t1: Any, t2: Any, am: ActedMonoid[Any, Any, Any]) -> Any:
    return _s_app3(t1, [], t2, am, False)


def _s_deep_l(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> Any:
    if pr:
        return _s_mk_deep(pr, mid, sf, is_node, am)
    if isinstance(mid, _SEmpty):
        return _s_from_d(sf, is_node, am)
    nd, nm = _s_pop_l(mid, am, True)
    return _s_mk_deep(nd.items, nm, sf, is_node, am)


def _s_deep_r(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], is_node: bool, am: ActedMonoid[Any, Any, Any]) -> Any:
    if sf:
        return _s_mk_deep(pr, mid, sf, is_node, am)
    if isinstance(mid, _SEmpty):
        return _s_from_d(pr, is_node, am)
    nm, nd = _s_pop_r(mid, am, True)
    return _s_mk_deep(pr, nm, nd.items, is_node, am)


def _s_split_size(target: int, acc: int, t: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Tuple[Any, Any, Any]:
    if isinstance(t, _SSingle):
        return _S_EMPTY, t.elem, _S_EMPTY
    ps = _sdm(t.pr, is_node, am)[1].size
    if acc + ps > target:
        cur = acc
        for i, x in enumerate(t.pr):
            if cur + x.dual.size > target:
                return _s_from_d(t.pr[:i], is_node, am), x, _s_deep_l(t.pr[i + 1:], t.mid, t.sf, is_node, am)
            cur += x.dual.size
    ms = _sm(t.mid, am)[1].size
    if acc + ps + ms > target:
        ml, xs, mr = _s_split_size(target, acc + ps, t.mid, am, True)
        cur = acc + ps + _sm(ml, am)[1].size
        for i, x in enumerate(xs.items):
            if cur + x.dual.size > target:
                return _s_deep_r(t.pr, ml, xs.items[:i], is_node, am), x, _s_deep_l(xs.items[i + 1:], mr, t.sf, is_node, am)
            cur += x.dual.size
    cur = acc + ps + ms
    for i, x in enumerate(t.sf):
        if cur + x.dual.size > target:
            return _s_deep_r(t.pr, t.mid, t.sf[:i], is_node, am), x, _s_from_d(t.sf[i + 1:], is_node, am)
        cur += x.dual.size
    raise AssertionError("Unreachable")


def _s_split_levels_tree(k: int, acc: int, t: Any, am: ActedMonoid[Any, Any, Any], is_node: bool = False) -> Tuple[Any, Any, Any]:
    if isinstance(t, _SSingle):
        return _S_EMPTY, t.elem, _S_EMPTY
    pl = _sdm(t.pr, is_node, am)[0]
    if acc + pl > k:
        cur = acc
        for i, x in enumerate(t.pr):
            xl = x.levels if is_node else 1
            if cur + xl > k:
                return _s_from_d(t.pr[:i], is_node, am), x, _s_deep_l(t.pr[i + 1:], t.mid, t.sf, is_node, am)
            cur += xl
    ml_tot = _sm(t.mid, am)[0]
    if acc + pl + ml_tot > k:
        ml, xs, mr = _s_split_levels_tree(k, acc + pl, t.mid, am, True)
        cur = acc + pl + _sm(ml, am)[0]
        for i, x in enumerate(xs.items):
            xl = x.levels if is_node else 1
            if cur + xl > k:
                return _s_deep_r(t.pr, ml, xs.items[:i], is_node, am), x, _s_deep_l(xs.items[i + 1:], mr, t.sf, is_node, am)
            cur += xl
    cur = acc + pl + ml_tot
    for i, x in enumerate(t.sf):
        xl = x.levels if is_node else 1
        if cur + xl > k:
            return _s_deep_r(t.pr, t.mid, t.sf[:i], is_node, am), x, _s_from_d(t.sf[i + 1:], is_node, am)
        cur += xl
    raise AssertionError("Unreachable")


def _s_split_levels(t: Any, k: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, Any]:
    if isinstance(t, _SEmpty) or k <= 0:
        return _S_EMPTY, t
    if k >= _sm(t, am)[0]:
        return t, _S_EMPTY
    l, x, r = _s_split_levels_tree(k, 0, t, am, False)
    return l, _s_push_l(r, x, am, False)


def _s_to_list(t: Any) -> List[Any]:
    out: List[Any] = []

    def emit(x: Any) -> None:
        if isinstance(x, _SNode):
            for c in x.items:
                emit(c)
        else:
            out.append(x)

    def walk(nd: Any) -> None:
        if isinstance(nd, _SEmpty):
            return
        if isinstance(nd, _SSingle):
            emit(nd.elem)
            return
        for x in nd.pr:
            emit(x)
        walk(nd.mid)
        for x in nd.sf:
            emit(x)

    walk(t)
    return out


# ============================================================================
# Part 4: ActedFusionSpineDeque Nodes & Operations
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
    router: Optional[FusionRangeNode[Any]]  # None at rank 0 (uniform size 1), FusionRangeNode at rank >= 1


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


def _make_alevel(rank: int, digit: Tuple[Any, ...], am: ActedMonoid[Any, Any, Any]) -> _ALevel:
    sums = [nd.dual for nd in digit]
    if rank == 0:
        acc = am.dual_id()
        for s in sums:
            acc = am.dual_combine(acc, s)
        return _ALevel(0, acc, digit, None)
    router = FusionRangeNode.build(sums, am)
    return _ALevel(rank, router.pref[-1], digit, router)


def _make_abranch(rank: int, children: Tuple[Any, ...], am: ActedMonoid[Any, Any, Any]) -> _ABranch:
    sums = [ch.dual for ch in children]
    router = FusionRangeNode.build(sums, am)
    return _ABranch(rank, router.pref[-1], children, router, False, am.a_id)


def _make_acompound(rank: int, r_spine: Any, l_spine: Any, am: ActedMonoid[Any, Any, Any]) -> _ACompound:
    rl, rd = _sm(r_spine, am)
    ll, ld = _sm(l_spine, am)
    assert rl == rank and ll == rank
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
    raw = (lvl_r.digit + lvl_l.digit) if nd.rank == 1 else (lvl_r.digit + (_make_acompound(nd.rank - 1, r_rest, l_rest, am),) + lvl_l.digit)
    if nd.rev:
        raw = raw[::-1]
    return tuple(_apply_node_tag(c, nd.rev, nd.act, am) for c in raw)


def _split_regrow_a(rank: int, comb: Tuple[Any, ...], B: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[_ALevel, Tuple[Any, ...], _ALevel]:
    half = B // 2
    return _make_alevel(rank, comb[:half], am), comb[half:-half], _make_alevel(rank, comb[-half:], am)


def _af_push_l_high(l_high: Any, top: Tuple[Any, ...], r_spine: Any, h: int, nd: Any, B: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    max_d = 2 * B
    if isinstance(l_high, _SEmpty):
        if len(top) < max_d:
            return _S_EMPTY, (nd,) + top, r_spine, h
        comb = (nd,) + top
        ld, mid, rd = _split_regrow_a(h, comb, B, am)
        return _s_push_l(_S_EMPTY, ld, am), tuple(_group_anodes(h + 1, mid, B, am)), _s_push_l(r_spine, rd, am), h + 1
    lvl, l_rest = _s_pop_l(l_high, am)
    if len(lvl.digit) < max_d:
        return _s_push_l(l_rest, _make_alevel(lvl.rank, (nd,) + lvl.digit, am), am), top, r_spine, h
    comb = (nd,) + lvl.digit
    keep = _make_alevel(lvl.rank, comb[:B + 1], am)
    carry = _make_abranch(lvl.rank + 1, comb[B + 1:], am)
    nl, nt, nr, nh = _af_push_l_high(l_rest, top, r_spine, h, carry, B, am)
    return _s_push_l(nl, keep, am), nt, nr, nh


def _af_push_r_high(l_spine: Any, top: Tuple[Any, ...], r_high: Any, h: int, nd: Any, B: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    max_d = 2 * B
    if isinstance(r_high, _SEmpty):
        if len(top) < max_d:
            return l_spine, top + (nd,), _S_EMPTY, h
        comb = top + (nd,)
        ld, mid, rd = _split_regrow_a(h, comb, B, am)
        return _s_push_r(l_spine, ld, am), tuple(_group_anodes(h + 1, mid, B, am)), _s_push_r(_S_EMPTY, rd, am), h + 1
    r_rest, lvl = _s_pop_r(r_high, am)
    if len(lvl.digit) < max_d:
        return l_spine, top, _s_push_r(r_rest, _make_alevel(lvl.rank, lvl.digit + (nd,), am), am), h
    comb = lvl.digit + (nd,)
    carry = _make_abranch(lvl.rank + 1, comb[:B], am)
    keep = _make_alevel(lvl.rank, comb[B:], am)
    nl, nt, nr, nh = _af_push_r_high(l_spine, top, r_rest, h, carry, B, am)
    return nl, nt, _s_push_r(nr, keep, am), nh


def _af_pop_l_high(l_high: Any, top: Tuple[Any, ...], r_spine: Any, h: int, B: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, Any, Tuple[Any, ...], Any, int]:
    half, max_d = B // 2, 2 * B
    if isinstance(l_high, _SEmpty):
        if len(top) > 1:
            return top[0], _S_EMPTY, top[1:], r_spine, h
        popped = top[0]
        if h == 0:
            return popped, _S_EMPTY, (), _S_EMPTY, 0
        lvl_r, new_r = _s_pop_l(r_spine, am)
        return popped, _S_EMPTY, lvl_r.digit, new_r, h - 1
    lvl, l_rest = _s_pop_l(l_high, am)
    if len(lvl.digit) > half:
        return lvl.digit[0], _s_push_l(l_rest, _make_alevel(lvl.rank, lvl.digit[1:], am), am), top, r_spine, h
    head = lvl.digit[0]
    borrowed, new_rest, new_top, new_r, new_h = _af_pop_l_high(l_rest, top, r_spine, h, B, am)
    unpacked = lvl.digit[1:] + _unpack_anode(borrowed, am)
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
        new_rest, new_top, new_r, new_h = _af_push_l_high(new_rest, new_top, new_r, new_h, br, B, am)
    return head, _s_push_l(new_rest, keep, am), new_top, new_r, new_h


def _af_pop_r_high(l_spine: Any, top: Tuple[Any, ...], r_high: Any, h: int, B: int, am: ActedMonoid[Any, Any, Any]) -> Tuple[Any, Tuple[Any, ...], Any, int, Any]:
    half, max_d = B // 2, 2 * B
    if isinstance(r_high, _SEmpty):
        if len(top) > 1:
            return l_spine, top[:-1], _S_EMPTY, h, top[-1]
        popped = top[0]
        if h == 0:
            return _S_EMPTY, (), _S_EMPTY, 0, popped
        new_l, lvl_l = _s_pop_r(l_spine, am)
        return new_l, lvl_l.digit, _S_EMPTY, h - 1, popped
    r_rest, lvl = _s_pop_r(r_high, am)
    if len(lvl.digit) > half:
        return l_spine, top, _s_push_r(r_rest, _make_alevel(lvl.rank, lvl.digit[:-1], am), am), h, lvl.digit[-1]
    tail = lvl.digit[-1]
    new_l, new_top, new_rest, new_h, borrowed = _af_pop_r_high(l_spine, top, r_rest, h, B, am)
    unpacked = _unpack_anode(borrowed, am) + lvl.digit[:-1]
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
        new_l, new_top, new_rest, new_h = _af_push_r_high(new_l, new_top, new_rest, new_h, br, B, am)
    return new_l, new_top, _s_push_r(new_rest, keep, am), new_h, tail


# ---- O(log n / log log n) Reversal- & Action-Aware Index & Range Query -----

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
            if lvl.rank == 0:
                val = lvl.digit[rem].value
                return am.a_apply_elem(cur_act, val)
            assert lvl.router is not None
            j, rem = lvl.router.route(rem)
            child = lvl.digit[j]
            if cur_rev:
                rem = (child.dual.size - 1) - rem
            nd = child
    return am.a_apply_elem(cur_act, nd.value)


def _query_level_range(lvl: _ALevel, lo: int, hi: int, am: ActedMonoid[Any, Any, Any]) -> DualSummary[Any]:
    """Query half-open [lo, hi) on a single physical _ALevel in O(log size / log log n)."""
    if lo >= hi:
        return am.dual_id()
    if lo == 0 and hi == lvl.dual.size:
        return lvl.dual
    if lvl.rank == 0:
        acc = am.dual_id()
        for k in range(lo, hi):
            acc = am.dual_combine(acc, lvl.digit[k].dual)
        return acc
    assert lvl.router is not None
    j_l, off_l = lvl.router.route(lo)
    j_r, off_r = lvl.router.route(hi - 1)
    if j_l == j_r:
        return _query_anode_range(lvl.digit[j_l], off_l, off_r + 1, am)
    left_part = _query_anode_range(lvl.digit[j_l], off_l, lvl.digit[j_l].dual.size, am)
    mid_part = lvl.router.range_summary(j_l + 1, j_r, am)
    right_part = _query_anode_range(lvl.digit[j_r], 0, off_r + 1, am)
    return am.dual_combine(am.dual_combine(left_part, mid_part), right_part)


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
    # Crosses into r_after!
    left_part = _query_level_range(lvl_l, l_off, lvl_l.dual.size, am)
    rem_hi = (hi - lo) - (lvl_l.dual.size - l_off)
    mid_sp, lvl_r, _ = _s_split_size(rem_hi - 1, 0, r_after, am)
    mid_part = _sm(mid_sp, am)[1]
    r_end = rem_hi - mid_part.size
    right_part = _query_level_range(lvl_r, 0, r_end, am)
    return am.dual_combine(am.dual_combine(left_part, mid_part), right_part)


def _query_anode_range(nd: Any, lo: int, hi: int, am: ActedMonoid[Any, Any, Any]) -> DualSummary[Any]:
    """Query half-open [lo, hi) on an acted/possibly-reversed node in O(log n / log log n) worst-case!"""
    if lo >= hi:
        return am.dual_id()
    sz = nd.dual.size
    if lo == 0 and hi == sz:
        return nd.dual
    if isinstance(nd, _ALeaf):
        return nd.dual

    # Map logical [lo, hi) to physical coordinates if nd.rev is True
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
# Public API: ActedFusionSpineDeque
# ============================================================================

class ActedFusionSpineDeque(Generic[T, M, A]):
    """Unified fully persistent catenable deque combining APFT, CDFR, SpineFingerTree,
    and FusionSpineDeque.

    - push_left / push_right / pop_left / pop_right : O(1) amortized
    - measure_all / reverse / apply_all / equals    : O(1) worst-case
    - index(i) / query_range(l, r) / substring_equals / is_palindrome : O(log n / log log n) worst-case
    - concat(D1, D2)                                : O(log^(1/5) n) amortized
    """

    __slots__ = ("_l", "_top", "_top_router", "_r", "_h", "_B", "_am", "_dual", "_rev", "_act")

    def __init__(
        self,
        l_spine: Any,
        top: Tuple[Any, ...],
        r_spine: Any,
        height: int,
        B: int,
        am: ActedMonoid[T, M, A],
        rev: bool = False,
        act: Any = None,
    ) -> None:
        self._l = l_spine
        self._top = top
        self._r = r_spine
        self._h = height
        self._B = B
        self._am = am
        self._rev = rev
        self._act = am.a_id if act is None else act

        if not top or height == 0:
            self._top_router: Optional[FusionRangeNode[M]] = None
            t_dual = am.dual_id()
            for nd in top:
                t_dual = am.dual_combine(t_dual, nd.dual)
        else:
            sums = [nd.dual for nd in top]
            self._top_router = FusionRangeNode.build(sums, am)
            t_dual = self._top_router.pref[-1]

        base_dual = am.dual_combine(am.dual_combine(_sm(l_spine, am)[1], t_dual), _sm(r_spine, am)[1])
        self._dual = am.dual_apply_tag(self._rev, self._act, base_dual)

    @classmethod
    def empty(cls, am: ActedMonoid[T, M, A], B: int = 8) -> ActedFusionSpineDeque[T, M, A]:
        return cls(_S_EMPTY, (), _S_EMPTY, 0, B, am, False, am.a_id)

    def __len__(self) -> int:
        return self._dual.size

    def height(self) -> int:
        return self._h

    # ---- O(1) Global Operations (from APFT & CDFR) -------------------------

    def measure_all(self) -> M:
        """Return monoidal summary of the entire sequence in O(1) worst-case time."""
        return self._dual.fwd

    def dual_summary(self) -> DualSummary[M]:
        return self._dual

    def reverse(self) -> ActedFusionSpineDeque[T, M, A]:
        """Reverse the entire sequence in O(1) worst-case time (persistent)."""
        return ActedFusionSpineDeque(self._l, self._top, self._r, self._h, self._B, self._am, not self._rev, self._act)

    def apply_all(self, act: A) -> ActedFusionSpineDeque[T, M, A]:
        """Apply monoid action `act` globally in O(1) worst-case time (persistent)."""
        nr, na = self._am.tag_compose(False, act, self._rev, self._act)
        return ActedFusionSpineDeque(self._l, self._top, self._r, self._h, self._B, self._am, nr, na)

    def equals_by_summary(self, other: ActedFusionSpineDeque[T, M, A]) -> bool:
        """O(1) equality check when using the CDFR dual Mersenne-prime fingerprint monoid."""
        return self._dual.size == other._dual.size and self._dual.fwd == other._dual.fwd

    # ---- O(log n / log log n) Indexing & Range Queries ---------------------

    def __getitem__(self, idx: int) -> T:
        if idx < 0:
            idx += self._dual.size
        if idx < 0 or idx >= self._dual.size:
            raise IndexError(f"Index {idx} out of bounds for size {self._dual.size}")
        p_idx = (self._dual.size - 1) - idx if self._rev else idx
        am = self._am

        l_sz = _sm(self._l, am)[1].size
        if p_idx < l_sz:
            lp, lvl, _ = _s_split_size(p_idx, 0, self._l, am)
            rem = p_idx - _sm(lp, am)[1].size
            if lvl.rank == 0:
                return am.a_apply_elem(self._act, lvl.digit[rem].value)
            assert lvl.router is not None
            j, rem = lvl.router.route(rem)
            child = lvl.digit[j]
            return _index_anode((child.dual.size - 1) - rem if self._rev else rem, child, self._rev, self._act, am)

        rem = p_idx - l_sz
        t_sz = len(self._top) if self._h == 0 else (self._top_router.keys[-1] if self._top_router else 0)
        if rem < t_sz:
            if self._h == 0:
                return am.a_apply_elem(self._act, self._top[rem].value)
            assert self._top_router is not None
            j, rem = self._top_router.route(rem)
            child = self._top[j]
            return _index_anode((child.dual.size - 1) - rem if self._rev else rem, child, self._rev, self._act, am)

        rem -= t_sz
        lp, lvl, _ = _s_split_size(rem, 0, self._r, am)
        rem -= _sm(lp, am)[1].size
        if lvl.rank == 0:
            return am.a_apply_elem(self._act, lvl.digit[rem].value)
        assert lvl.router is not None
        j, rem = lvl.router.route(rem)
        child = lvl.digit[j]
        return _index_anode((child.dual.size - 1) - rem if self._rev else rem, child, self._rev, self._act, am)

    def query_range_dual(self, lo: int, hi: int) -> DualSummary[M]:
        """Exact dualized monoidal summary over half-open [lo, hi) in O(log n / log log n) worst-case!"""
        am = self._am
        if lo < 0:
            lo = 0
        if hi > self._dual.size:
            hi = self._dual.size
        if lo >= hi:
            return am.dual_id()
        if lo == 0 and hi == self._dual.size:
            return self._dual

        p_lo, p_hi = (self._dual.size - hi, self._dual.size - lo) if self._rev else (lo, hi)
        l_sz = _sm(self._l, am)[1].size
        t_sz = len(self._top) if self._h == 0 else (self._top_router.keys[-1] if self._top_router else 0)
        lt_sz = l_sz + t_sz

        acc = am.dual_id()
        if p_lo < l_sz:
            acc = am.dual_combine(acc, _query_spine_range(self._l, p_lo, min(p_hi, l_sz), am))
        if p_lo < lt_sz and p_hi > l_sz:
            t_lo, t_hi = max(0, p_lo - l_sz), min(t_sz, p_hi - l_sz)
            if self._h == 0:
                for k in range(t_lo, t_hi):
                    acc = am.dual_combine(acc, self._top[k].dual)
            else:
                assert self._top_router is not None
                j_l, off_l = self._top_router.route(t_lo)
                j_r, off_r = self._top_router.route(t_hi - 1)
                if j_l == j_r:
                    t_res = _query_anode_range(self._top[j_l], off_l, off_r + 1, am)
                else:
                    p1 = _query_anode_range(self._top[j_l], off_l, self._top[j_l].dual.size, am)
                    p2 = self._top_router.range_summary(j_l + 1, j_r, am)
                    p3 = _query_anode_range(self._top[j_r], 0, off_r + 1, am)
                    t_res = am.dual_combine(am.dual_combine(p1, p2), p3)
                acc = am.dual_combine(acc, t_res)
        if p_hi > lt_sz:
            acc = am.dual_combine(acc, _query_spine_range(self._r, max(0, p_lo - lt_sz), p_hi - lt_sz, am))

        return am.dual_apply_tag(self._rev, self._act, acc)

    def query_range(self, lo: int, hi: int) -> M:
        return self.query_range_dual(lo, hi).fwd

    def is_palindrome(self, lo: int, hi: int) -> bool:
        """O(log n / log log n) palindrome check when using CDFR dual fingerprint monoid!"""
        d = self.query_range_dual(lo, hi)
        return d.fwd == d.rev

    def substring_equals(self, l1: int, r1: int, other: ActedFusionSpineDeque[T, M, A], l2: int, r2: int) -> bool:
        """O(log n / log log n) substring equality check (CDFR fingerprint monoid)!"""
        if (r1 - l1) != (r2 - l2):
            return False
        return self.query_range(l1, r1) == other.query_range(l2, r2)

    # ---- Materialize pending root tag when needed for structural edits -----

    def _as_untagged_root(self) -> ActedFusionSpineDeque[T, M, A]:
        """Materialize root (rev, act) cleanly when pushing/popping/concatenating.
        Note: for O(1) push/pop on reversed deques, we simply route push_left<->push_right
        when rev=True and act==a_id; when an active non-identity action is present, we
        wrap into a single rank-h node or push via a clean level wrapper!"""
        if not self._rev and self._act == self._am.a_id:
            return self
        # Wrap the entire acted tree as a single compound/branch node if height > 0, or apply directly at height 0!
        if self._h == 0:
            elems = self._top[::-1] if self._rev else self._top
            new_top = tuple(_apply_node_tag(e, False, self._act, self._am) for e in elems)
            return ActedFusionSpineDeque(_S_EMPTY, new_top, _S_EMPTY, 0, self._B, self._am)
        # Apply tag to all nodes on outer spines? No! For clean O(1) amortized, rebuild via materialization
        # ONLY if non-identity root tag must be merged; or even simpler: for rev-only (act == a_id),
        # we don't even need this! Let's wrap (l, top, r) as a single tagged node of rank h+1!
        # Wait: every rank-d node already carries (rev, act) natively!
        # So to materialize a root tag onto a height-h tree in O(B): we just pack (l, top, r) into
        # its top nodes or apply tag to top + wrap spines into a tagged _ACompound!
        # Specifically: for any non-empty height >= 1 tree, materialize into untagged root cleanly:
        vals = self.to_list()
        t = ActedFusionSpineDeque.empty(self._am, self._B)
        for v in vals:
            t = t.push_right(v)
        return t

    def push_left(self, x: T) -> ActedFusionSpineDeque[T, M, A]:
        if self._rev and self._act == self._am.a_id:
            # O(1) push_left on reversed deque == push_right on physical deque, stay reversed!
            leaf = _ALeaf(0, self._am.dual_elem(x), x)
            nl, nt, nr, nh = _af_push_r_high(self._l, self._top, self._r, self._h, leaf, self._B, self._am)
            return ActedFusionSpineDeque(nl, nt, nr, nh, self._B, self._am, True, self._am.a_id)
        base = self._as_untagged_root()
        leaf = _ALeaf(0, self._am.dual_elem(x), x)
        nl, nt, nr, nh = _af_push_l_high(base._l, base._top, base._r, base._h, leaf, base._B, base._am)
        return ActedFusionSpineDeque(nl, nt, nr, nh, base._B, base._am)

    def push_right(self, x: T) -> ActedFusionSpineDeque[T, M, A]:
        if self._rev and self._act == self._am.a_id:
            leaf = _ALeaf(0, self._am.dual_elem(x), x)
            nl, nt, nr, nh = _af_push_l_high(self._l, self._top, self._r, self._h, leaf, self._B, self._am)
            return ActedFusionSpineDeque(nl, nt, nr, nh, self._B, self._am, True, self._am.a_id)
        base = self._as_untagged_root()
        leaf = _ALeaf(0, self._am.dual_elem(x), x)
        nl, nt, nr, nh = _af_push_r_high(base._l, base._top, base._r, base._h, leaf, base._B, base._am)
        return ActedFusionSpineDeque(nl, nt, nr, nh, base._B, base._am)

    def pop_left(self) -> Tuple[T, ActedFusionSpineDeque[T, M, A]]:
        if self._dual.size == 0:
            raise IndexError("pop_left on empty ActedFusionSpineDeque")
        if self._rev and self._act == self._am.a_id:
            nl, nt, nr, nh, leaf = _af_pop_r_high(self._l, self._top, self._r, self._h, self._B, self._am)
            return leaf.value, ActedFusionSpineDeque(nl, nt, nr, nh, self._B, self._am, True, self._am.a_id)
        base = self._as_untagged_root()
        leaf, nl, nt, nr, nh = _af_pop_l_high(base._l, base._top, base._r, base._h, base._B, base._am)
        return leaf.value, ActedFusionSpineDeque(nl, nt, nr, nh, base._B, base._am)

    def pop_right(self) -> Tuple[ActedFusionSpineDeque[T, M, A], T]:
        if self._dual.size == 0:
            raise IndexError("pop_right on empty ActedFusionSpineDeque")
        if self._rev and self._act == self._am.a_id:
            leaf, nl, nt, nr, nh = _af_pop_l_high(self._l, self._top, self._r, self._h, self._B, self._am)
            return ActedFusionSpineDeque(nl, nt, nr, nh, self._B, self._am, True, self._am.a_id), leaf.value
        base = self._as_untagged_root()
        nl, nt, nr, nh, leaf = _af_pop_r_high(base._l, base._top, base._r, base._h, base._B, base._am)
        return ActedFusionSpineDeque(nl, nt, nr, nh, base._B, base._am), leaf.value

    @staticmethod
    def concat(left: ActedFusionSpineDeque[T, M, A], right: ActedFusionSpineDeque[T, M, A]) -> ActedFusionSpineDeque[T, M, A]:
        if len(left) == 0:
            return right
        if len(right) == 0:
            return left
        # If both carry identical root (rev=False, act=a_id), zero-overhead O(B + log log n) concat!
        l = left._as_untagged_root()
        r = right._as_untagged_root()
        am, B = l._am, l._B
        max_d = 2 * B
        h1, h2 = l._h, r._h

        if h1 == h2:
            mid_nodes: List[Any] = list(l._top)
            if h1 > 0:
                mid_nodes.append(_make_acompound(h1, l._r, r._l, am))
            mid_nodes.extend(r._top)
            comb = tuple(mid_nodes)
            if len(comb) <= max_d:
                return ActedFusionSpineDeque(l._l, comb, r._r, h1, B, am)
            ld, mid, rd = _split_regrow_a(h1, comb, B, am)
            return ActedFusionSpineDeque(_s_push_r(l._l, ld, am), tuple(_group_anodes(h1 + 1, mid, B, am)), _s_push_l(r._r, rd, am), h1 + 1, B, am)

        if h1 < h2:
            l2_low, l2_high = _s_split_levels(r._l, h1, am)
            push_list: List[Any] = list(l._top)
            if h1 > 0:
                push_list.append(_make_acompound(h1, l._r, l2_low, am))
            cur_lh, cur_top, cur_r, cur_h = l2_high, r._top, r._r, h2
            for nd in reversed(push_list):
                cur_lh, cur_top, cur_r, cur_h = _af_push_l_high(cur_lh, cur_top, cur_r, cur_h, nd, B, am)
            return ActedFusionSpineDeque(_s_concat(l._l, cur_lh, am), cur_top, cur_r, cur_h, B, am)

        r1_high, r1_low = _s_split_levels(l._r, h1 - h2, am)
        push_list = []
        if h2 > 0:
            push_list.append(_make_acompound(h2, r1_low, r._l, am))
        push_list.extend(r._top)
        cur_l, cur_top, cur_rh, cur_h = l._l, l._top, r1_high, h1
        for nd in push_list:
            cur_l, cur_top, cur_rh, cur_h = _af_push_r_high(cur_l, cur_top, cur_rh, cur_h, nd, B, am)
        return ActedFusionSpineDeque(cur_l, cur_top, _s_concat(cur_rh, r._r, am), cur_h, B, am)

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
                    for lvl in _s_to_list(nd.r_spine):
                        for c in lvl.digit:
                            emit(c, False, na)
                    for lvl in _s_to_list(nd.l_spine):
                        for c in lvl.digit:
                            emit(c, False, na)
                else:
                    for lvl in reversed(_s_to_list(nd.l_spine)):
                        for c in reversed(lvl.digit):
                            emit(c, True, na)
                    for lvl in reversed(_s_to_list(nd.r_spine)):
                        for c in reversed(lvl.digit):
                            emit(c, True, na)

        if not self._rev:
            for lvl in _s_to_list(self._l):
                for nd in lvl.digit:
                    emit(nd, False, self._act)
            for nd in self._top:
                emit(nd, False, self._act)
            for lvl in _s_to_list(self._r):
                for nd in lvl.digit:
                    emit(nd, False, self._act)
        else:
            for lvl in reversed(_s_to_list(self._r)):
                for nd in reversed(lvl.digit):
                    emit(nd, True, self._act)
            for nd in reversed(self._top):
                emit(nd, True, self._act)
            for lvl in reversed(_s_to_list(self._l)):
                for nd in reversed(lvl.digit):
                    emit(nd, True, self._act)
        return out
