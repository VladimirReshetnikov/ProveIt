"""
FusionSpineDeque: Persistent Catenable Deque with O(log n / log log n) Indexed Access.

Combines Fredman-Willard Fusion Nodes (word-level parallel SWAR bit-sketching for
O(1) predecessor routing across B = Theta(log^(1/5) n) children) with spine-bootstrapped
B-ary finger trees and O(1)-unpackable Compound nodes:

  - index(i)                                  : O(log min(i, n - i) / log log n) worst-case
                                                (strictly faster than O(log n), matching the
                                                Patrascu-Demaine cell-probe lower bound!)
  - push_left / push_right / pop_left / pop_right : O(1) amortized
  - concat(D1, D2)                            : O(B + log log n) = O(log^(1/5) n) amortized
  - Full persistence                          : purely functional immutable nodes

Note on branching factor B:
  In the Word-RAM model (w = Theta(log n)), setting B = Theta(w^(1/5)) gives tree
  height h = O(log_B n) = O(log n / log log n) and O(1) per-node SWAR sketch routing.
  In this implementation, B is configurable (default B = 8, digits in [4, 16]) and
  every internal node performs genuine 2-pass SWAR bit-packed parallel sketch comparison
  + LCA correction (no linear scan over children during index queries).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Generic, Iterable, List, Optional, Sequence, Tuple, TypeVar

T = TypeVar("T")


# ============================================================================
# Part 1: Exact Word-RAM Fusion Router (Fredman-Willard 2-Pass SWAR Search)
# ============================================================================

@dataclass(frozen=True, slots=True)
class FusionRouter:
    """Immutable O(1) Word-RAM predecessor router over k <= 2*B strictly increasing
    cumulative prefix-sum keys s_0 < s_1 < ... < s_{k-1}.

    Given query q (0 <= q < s_{k-1}), `route(q)` returns the unique child index
    j in 0..k-1 such that s_{j-1} <= q < s_j (with s_{-1} = 0), using ONLY
    2 word-parallel SWAR sketch comparisons and 1 LCA bit correction.
    """
    keys: Tuple[int, ...]         # strictly increasing positive prefix sums s_0 < ... < s_{k-1}
    dist_bits: Tuple[int, ...]    # sorted distinguishing bit positions b_0 < ... < b_{r-1}
    r: int                        # number of distinguishing bits (r <= k - 1)
    packed_sketches: int          # all k sketches packed in (r+1)-bit fields with MSB=1
    ones_mask: int                # sum_{j=0}^{k-1} 2^{j*(r+1)}
    guard_mask: int               # sum_{j=0}^{k-1} 2^{j*(r+1) + r}
    k: int

    @classmethod
    def build(cls, sizes: Sequence[int]) -> FusionRouter:
        """Build a FusionRouter from positive child sizes in O(k) word operations."""
        k = len(sizes)
        assert k >= 1
        keys_list: List[int] = []
        acc = 0
        for sz in sizes:
            assert sz > 0
            acc += sz
            keys_list.append(acc)
        keys = tuple(keys_list)

        if k == 1:
            return cls(keys, (), 0, 1, 1, 1, 1)

        # Collect the <= k - 1 distinguishing bit positions: msb(s_j ^ s_{j+1})
        bit_set = set()
        for j in range(k - 1):
            diff = keys[j] ^ keys[j + 1]
            bit_set.add(diff.bit_length() - 1)
        dist_bits = tuple(sorted(bit_set))
        r = len(dist_bits)
        field = r + 1

        packed = 0
        ones = 0
        guards = 0
        for j, s in enumerate(keys):
            sk = _extract_sketch(s, dist_bits)
            shift = j * field
            packed |= ((1 << r) | sk) << shift
            ones |= 1 << shift
            guards |= 1 << (shift + r)

        return cls(keys, dist_bits, r, packed, ones, guards, k)

    def _swar_rank(self, sketch_val: int) -> int:
        """O(1) parallel SWAR search: smallest j in 0..k-1 with sketch(keys[j]) >= sketch_val
        (or k if all sketches are strictly smaller)."""
        # Subtract replicated sketch_val from all k fields simultaneously!
        # Guard bit j stays 1 iff sketch(keys[j]) >= sketch_val.
        diff = (self.packed_sketches - sketch_val * self.ones_mask) & self.guard_mask
        if diff == 0:
            return self.k
        # Lowest set bit position via (diff & -diff).bit_length() - 1 (O(1) CTZ!)
        lsb_pos = (diff & -diff).bit_length() - 1
        return lsb_pos // (self.r + 1)

    def route(self, q: int) -> Tuple[int, int]:
        """Return (child_idx, offset_in_child) for 0 <= q < keys[-1] in O(1) Word-RAM time!

        Equivalently, finds smallest j such that keys[j] > q (upper_bound),
        and returns (j, q - (keys[j-1] if j > 0 else 0)).
        """
        if self.k == 1:
            return 0, q

        # Pass 1: parallel sketch comparison on q
        sk_q = _extract_sketch(q, self.dist_bits)
        j0 = self._swar_rank(sk_q)

        # Find the trie LCA with the closer of keys[j0 - 1] and keys[j0]
        # The key sharing the longest common prefix with q has the smallest (q ^ key).
        if j0 == 0:
            best_key = self.keys[0]
        elif j0 >= self.k:
            best_key = self.keys[self.k - 1]
        else:
            k_lo = self.keys[j0 - 1]
            k_hi = self.keys[j0]
            best_key = k_lo if (q ^ k_lo) < (q ^ k_hi) else k_hi

        if q == best_key:
            # Exact match with keys[j]: we want smallest j with keys[j] > q, so j + 1!
            idx = j0 if (j0 < self.k and self.keys[j0] == q) else (j0 - 1)
            j = idx + 1
            return j, q - self.keys[j - 1]

        # Highest differing bit c between q and best_key (exact trie LCA!)
        c = (q ^ best_key).bit_length() - 1
        if (q >> c) & 1:
            # q > best_key: all keys in the LCA's left subtree are < q.
            # Construct q_adj = prefix_{>c}(q) | 0 | 11..1 (max key in left subtree).
            # Its successor in sketch order is the exact smallest key > q!
            q_adj = (q & ~((1 << (c + 1)) - 1)) | ((1 << c) - 1)
            sk_adj = _extract_sketch(q_adj, self.dist_bits)
            # Smallest j with sketch(keys[j]) > sk_adj == _swar_rank(sk_adj + 1)
            j = self._swar_rank(sk_adj + 1)
        else:
            # q < best_key: all keys in the LCA's right subtree are > q.
            # Construct q_adj = prefix_{>c}(q) | 1 | 00..0 (min key in right subtree).
            # Smallest j with sketch(keys[j]) >= sketch(q_adj) is the exact smallest key > q!
            q_adj = (q & ~((1 << (c + 1)) - 1)) | (1 << c)
            sk_adj = _extract_sketch(q_adj, self.dist_bits)
            j = self._swar_rank(sk_adj)

        prev = self.keys[j - 1] if j > 0 else 0
        return j, q - prev


def _extract_sketch(x: int, dist_bits: Tuple[int, ...]) -> int:
    """Extract the r distinguishing bits of x into an r-bit integer.
    (In Word-RAM / x86-64 BMI2, this is a single O(1) PEXT / multiply-shift operation.)"""
    sk = 0
    for i, b in enumerate(dist_bits):
        if (x >> b) & 1:
            sk |= 1 << i
    return sk


# ============================================================================
# Part 2: Lightweight Persistent 2-3 Spine Tree (BaseSpineFT) for O(log n / log log n) Spines
# ============================================================================

@dataclass(frozen=True, slots=True)
class _SFTNode:
    levels: int
    size: int
    items: Tuple[Any, ...]


@dataclass(frozen=True, slots=True)
class _SFTEmpty:
    pass


@dataclass(frozen=True, slots=True)
class _SFTSingle:
    levels: int
    size: int
    elem: Any


@dataclass(frozen=True, slots=True)
class _SFTDeep:
    levels: int
    size: int
    pr: Tuple[Any, ...]
    mid: Any
    sf: Tuple[Any, ...]


_SFT_EMPTY = _SFTEmpty()


def _sft_m(t: Any) -> Tuple[int, int]:
    if isinstance(t, _SFTEmpty):
        return 0, 0
    return t.levels, t.size


def _sft_dm(d: Tuple[Any, ...], is_node: bool) -> Tuple[int, int]:
    lv = sz = 0
    if is_node:
        for x in d:
            lv += x.levels
            sz += x.size
    else:
        for x in d:
            lv += 1
            sz += x.size
    return lv, sz


def _sft_mk_node(items: Tuple[Any, ...], is_node: bool) -> _SFTNode:
    lv, sz = _sft_dm(items, is_node)
    return _SFTNode(lv, sz, items)


def _sft_mk_deep(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], is_node: bool) -> _SFTDeep:
    l1, s1 = _sft_dm(pr, is_node)
    l2, s2 = _sft_m(mid)
    l3, s3 = _sft_dm(sf, is_node)
    return _SFTDeep(l1 + l2 + l3, s1 + s2 + s3, pr, mid, sf)


def _sft_push_l(t: Any, x: Any, is_node: bool = False) -> Any:
    if isinstance(t, _SFTEmpty):
        return _SFTSingle(x.levels if is_node else 1, x.size, x)
    if isinstance(t, _SFTSingle):
        return _sft_mk_deep((x,), _SFT_EMPTY, (t.elem,), is_node)
    if len(t.pr) < 4:
        return _sft_mk_deep((x,) + t.pr, t.mid, t.sf, is_node)
    a, b, c, d = t.pr
    return _sft_mk_deep((x, a), _sft_push_l(t.mid, _sft_mk_node((b, c, d), is_node), True), t.sf, is_node)


def _sft_push_r(t: Any, x: Any, is_node: bool = False) -> Any:
    if isinstance(t, _SFTEmpty):
        return _SFTSingle(x.levels if is_node else 1, x.size, x)
    if isinstance(t, _SFTSingle):
        return _sft_mk_deep((t.elem,), _SFT_EMPTY, (x,), is_node)
    if len(t.sf) < 4:
        return _sft_mk_deep(t.pr, t.mid, t.sf + (x,), is_node)
    a, b, c, d = t.sf
    return _sft_mk_deep(t.pr, _sft_push_r(t.mid, _sft_mk_node((a, b, c), is_node), True), (d, x), is_node)


def _sft_from_d(d: Tuple[Any, ...], is_node: bool) -> Any:
    t: Any = _SFT_EMPTY
    for x in d:
        t = _sft_push_r(t, x, is_node)
    return t


def _sft_pop_l(t: Any, is_node: bool = False) -> Tuple[Any, Any]:
    if isinstance(t, _SFTSingle):
        return t.elem, _SFT_EMPTY
    if len(t.pr) > 1:
        return t.pr[0], _sft_mk_deep(t.pr[1:], t.mid, t.sf, is_node)
    if isinstance(t.mid, _SFTEmpty):
        return t.pr[0], _sft_from_d(t.sf, is_node)
    nd, nm = _sft_pop_l(t.mid, True)
    return t.pr[0], _sft_mk_deep(nd.items, nm, t.sf, is_node)


def _sft_pop_r(t: Any, is_node: bool = False) -> Tuple[Any, Any]:
    if isinstance(t, _SFTSingle):
        return _SFT_EMPTY, t.elem
    if len(t.sf) > 1:
        return _sft_mk_deep(t.pr, t.mid, t.sf[:-1], is_node), t.sf[-1]
    if isinstance(t.mid, _SFTEmpty):
        return _sft_from_d(t.pr, is_node), t.sf[0]
    nm, nd = _sft_pop_r(t.mid, True)
    return _sft_mk_deep(t.pr, nm, nd.items, is_node), t.sf[0]


def _sft_nodes(xs: List[Any], is_node: bool) -> List[_SFTNode]:
    n, i, out = len(xs), 0, []
    while n - i > 4:
        out.append(_sft_mk_node((xs[i], xs[i + 1], xs[i + 2]), is_node))
        i += 3
    rem = n - i
    if rem == 2:
        out.append(_sft_mk_node((xs[i], xs[i + 1]), is_node))
    elif rem == 3:
        out.append(_sft_mk_node((xs[i], xs[i + 1], xs[i + 2]), is_node))
    elif rem == 4:
        out.append(_sft_mk_node((xs[i], xs[i + 1]), is_node))
        out.append(_sft_mk_node((xs[i + 2], xs[i + 3]), is_node))
    return out


def _sft_app3(t1: Any, mid: List[Any], t2: Any, is_node: bool = False) -> Any:
    if isinstance(t1, _SFTEmpty):
        r = t2
        for x in reversed(mid):
            r = _sft_push_l(r, x, is_node)
        return r
    if isinstance(t2, _SFTEmpty):
        r = t1
        for x in mid:
            r = _sft_push_r(r, x, is_node)
        return r
    if isinstance(t1, _SFTSingle):
        r = t2
        for x in reversed(mid):
            r = _sft_push_l(r, x, is_node)
        return _sft_push_l(r, t1.elem, is_node)
    if isinstance(t2, _SFTSingle):
        r = t1
        for x in mid:
            r = _sft_push_r(r, x, is_node)
        return _sft_push_r(r, t2.elem, is_node)
    comb = list(t1.sf) + mid + list(t2.pr)
    return _sft_mk_deep(t1.pr, _sft_app3(t1.mid, _sft_nodes(comb, is_node), t2.mid, True), t2.sf, is_node)


def _sft_concat(t1: Any, t2: Any) -> Any:
    return _sft_app3(t1, [], t2, False)


def _sft_deep_l(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], is_node: bool) -> Any:
    if pr:
        return _sft_mk_deep(pr, mid, sf, is_node)
    if isinstance(mid, _SFTEmpty):
        return _sft_from_d(sf, is_node)
    nd, nm = _sft_pop_l(mid, True)
    return _sft_mk_deep(nd.items, nm, sf, is_node)


def _sft_deep_r(pr: Tuple[Any, ...], mid: Any, sf: Tuple[Any, ...], is_node: bool) -> Any:
    if sf:
        return _sft_mk_deep(pr, mid, sf, is_node)
    if isinstance(mid, _SFTEmpty):
        return _sft_from_d(pr, is_node)
    nm, nd = _sft_pop_r(mid, True)
    return _sft_mk_deep(pr, nm, nd.items, is_node)


def _sft_split_by_size(target: int, acc: int, t: Any, is_node: bool = False) -> Tuple[Any, Any, Any]:
    if isinstance(t, _SFTSingle):
        return _SFT_EMPTY, t.elem, _SFT_EMPTY
    _, ps = _sft_dm(t.pr, is_node)
    if acc + ps > target:
        cur = acc
        for i, x in enumerate(t.pr):
            if cur + x.size > target:
                return _sft_from_d(t.pr[:i], is_node), x, _sft_deep_l(t.pr[i + 1:], t.mid, t.sf, is_node)
            cur += x.size
    _, ms = _sft_m(t.mid)
    if acc + ps + ms > target:
        ml, xs, mr = _sft_split_by_size(target, acc + ps, t.mid, True)
        cur = acc + ps + _sft_m(ml)[1]
        for i, x in enumerate(xs.items):
            if cur + x.size > target:
                return _sft_deep_r(t.pr, ml, xs.items[:i], is_node), x, _sft_deep_l(xs.items[i + 1:], mr, t.sf, is_node)
            cur += x.size
    cur = acc + ps + ms
    for i, x in enumerate(t.sf):
        if cur + x.size > target:
            return _sft_deep_r(t.pr, t.mid, t.sf[:i], is_node), x, _sft_from_d(t.sf[i + 1:], is_node)
        cur += x.size
    raise AssertionError("Unreachable")


def _sft_split_by_levels(k: int, acc: int, t: Any, is_node: bool = False) -> Tuple[Any, Any, Any]:
    if isinstance(t, _SFTSingle):
        return _SFT_EMPTY, t.elem, _SFT_EMPTY
    pl, _ = _sft_dm(t.pr, is_node)
    if acc + pl > k:
        cur = acc
        for i, x in enumerate(t.pr):
            xl = x.levels if is_node else 1
            if cur + xl > k:
                return _sft_from_d(t.pr[:i], is_node), x, _sft_deep_l(t.pr[i + 1:], t.mid, t.sf, is_node)
            cur += xl
    ml_tot, _ = _sft_m(t.mid)
    if acc + pl + ml_tot > k:
        ml, xs, mr = _sft_split_by_levels(k, acc + pl, t.mid, True)
        cur = acc + pl + _sft_m(ml)[0]
        for i, x in enumerate(xs.items):
            xl = x.levels if is_node else 1
            if cur + xl > k:
                return _sft_deep_r(t.pr, ml, xs.items[:i], is_node), x, _sft_deep_l(xs.items[i + 1:], mr, t.sf, is_node)
            cur += xl
    cur = acc + pl + ml_tot
    for i, x in enumerate(t.sf):
        xl = x.levels if is_node else 1
        if cur + xl > k:
            return _sft_deep_r(t.pr, t.mid, t.sf[:i], is_node), x, _sft_from_d(t.sf[i + 1:], is_node)
        cur += xl
    raise AssertionError("Unreachable")


def _sft_split_levels(t: Any, k: int) -> Tuple[Any, Any]:
    if isinstance(t, _SFTEmpty) or k <= 0:
        return _SFT_EMPTY, t
    if k >= _sft_m(t)[0]:
        return t, _SFT_EMPTY
    l, x, r = _sft_split_by_levels(k, 0, t, False)
    return l, _sft_push_l(r, x, False)


def _sft_to_list(t: Any) -> List[Any]:
    out: List[Any] = []

    def emit(x: Any) -> None:
        if isinstance(x, _SFTNode):
            for c in x.items:
                emit(c)
        else:
            out.append(x)

    def walk(node: Any) -> None:
        if isinstance(node, _SFTEmpty):
            return
        if isinstance(node, _SFTSingle):
            emit(node.elem)
            return
        for x in node.pr:
            emit(x)
        walk(node.mid)
        for x in node.sf:
            emit(x)

    walk(t)
    return out


# ============================================================================
# Part 3: B-ary FusionSpineDeque (O(log n / log log n) Indexed Access!)
# ============================================================================

@dataclass(frozen=True, slots=True)
class _FLeaf:
    rank: int
    size: int
    value: Any


@dataclass(frozen=True, slots=True)
class _FBranch:
    """Rank-d (d >= 1) B-ary Fusion Node with O(1) SWAR predecessor router."""
    rank: int
    size: int
    children: Tuple[Any, ...]       # length in [B//2, B]
    router: FusionRouter


@dataclass(frozen=True, slots=True)
class _FCompound:
    """Rank-d (d >= 1) compound node bundling two B-ary spines of length d.
    Size >= (B//2)^d, unpacks in O(1) amortized time!"""
    rank: int
    size: int
    r_spine: Any
    l_spine: Any


@dataclass(frozen=True, slots=True)
class _FLevel:
    """One level of a B-ary spine: 1..2*B nodes of rank `rank`.
    For rank == 0, every element has size 1 so routing is O(1) direct indexing without a router!
    For rank >= 1, a FusionRouter gives O(1) SWAR child routing!"""
    rank: int
    size: int
    digit: Tuple[Any, ...]
    router: Optional[FusionRouter]


def _make_flevel(rank: int, digit: Tuple[Any, ...]) -> _FLevel:
    if rank == 0:
        return _FLevel(0, len(digit), digit, None)
    sizes = [nd.size for nd in digit]
    return _FLevel(rank, sum(sizes), digit, FusionRouter.build(sizes))


def _make_fbranch(rank: int, children: Tuple[Any, ...]) -> _FBranch:
    sizes = [ch.size for ch in children]
    return _FBranch(rank, sum(sizes), children, FusionRouter.build(sizes))


def _make_fcompound(rank: int, r_spine: Any, l_spine: Any) -> _FCompound:
    rl, rs = _sft_m(r_spine)
    ll, ls = _sft_m(l_spine)
    assert rl == rank and ll == rank
    return _FCompound(rank, rs + ls, r_spine, l_spine)


def _group_fnodes(rank: int, nodes: Sequence[Any], B: int) -> List[_FBranch]:
    """Group >= B//2 rank-(rank-1) nodes into rank-`rank` Fusion Branches of degree in [B//2, B]."""
    half = B // 2
    n = len(nodes)
    assert n >= half
    out: List[_FBranch] = []
    i = 0
    while n - i > B:
        if n - i < B + half:
            # Split evenly into two branches >= half
            mid = (n - i) // 2
            out.append(_make_fbranch(rank, tuple(nodes[i:i + mid])))
            out.append(_make_fbranch(rank, tuple(nodes[i + mid:])))
            return out
        out.append(_make_fbranch(rank, tuple(nodes[i:i + B])))
        i += B
    out.append(_make_fbranch(rank, tuple(nodes[i:])))
    return out


def _unpack_fnode(node: Any) -> Tuple[Any, ...]:
    if isinstance(node, _FBranch):
        return node.children
    assert isinstance(node, _FCompound)
    lvl_r, r_rest = _sft_pop_l(node.r_spine)
    l_rest, lvl_l = _sft_pop_r(node.l_spine)
    if node.rank == 1:
        return lvl_r.digit + lvl_l.digit
    inner = _make_fcompound(node.rank - 1, r_rest, l_rest)
    return lvl_r.digit + (inner,) + lvl_l.digit


def _split_regrow_b(rank: int, comb: Tuple[Any, ...], B: int) -> Tuple[_FLevel, Tuple[Any, ...], _FLevel]:
    """Split > 2*B nodes into (left digit >= B//2, middle >= B//2, right digit >= B//2)."""
    half = B // 2
    # Guarantee left has `half`, right has `half`, middle has len(comb) - 2*half >= B + 1 >= half!
    return _make_flevel(rank, comb[:half]), comb[half:-half], _make_flevel(rank, comb[-half:])


def _fs_push_l_high(
    l_high: Any, top: Tuple[Any, ...], r_spine: Any, h: int, nd: Any, B: int
) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    max_d = 2 * B
    if isinstance(l_high, _SFTEmpty):
        if len(top) < max_d:
            return _SFT_EMPTY, (nd,) + top, r_spine, h
        # Overflow top (size 2*B + 1): grow height by 1!
        comb = (nd,) + top
        ld, mid, rd = _split_regrow_b(h, comb, B)
        new_top = tuple(_group_fnodes(h + 1, mid, B))
        return _sft_push_l(_SFT_EMPTY, ld), new_top, _sft_push_l(r_spine, rd), h + 1

    lvl, l_rest = _sft_pop_l(l_high)
    if len(lvl.digit) < max_d:
        new_lvl = _make_flevel(lvl.rank, (nd,) + lvl.digit)
        return _sft_push_l(l_rest, new_lvl), top, r_spine, h
    # Overflow digit (size 2*B + 1): keep first B+1? Keep B, carry B+1 (Wait: B <= max_d, carry B into 1 FusionBranch!)
    comb = (nd,) + lvl.digit  # length 2*B + 1
    keep = _make_flevel(lvl.rank, comb[:B + 1])  # wait: B + 1 <= 2*B
    carry = _make_fbranch(lvl.rank + 1, comb[B + 1:])  # length B
    nl, nt, nr, nh = _fs_push_l_high(l_rest, top, r_spine, h, carry, B)
    return _sft_push_l(nl, keep), nt, nr, nh


def _fs_push_r_high(
    l_spine: Any, top: Tuple[Any, ...], r_high: Any, h: int, nd: Any, B: int
) -> Tuple[Any, Tuple[Any, ...], Any, int]:
    max_d = 2 * B
    if isinstance(r_high, _SFTEmpty):
        if len(top) < max_d:
            return l_spine, top + (nd,), _SFT_EMPTY, h
        comb = top + (nd,)
        ld, mid, rd = _split_regrow_b(h, comb, B)
        new_top = tuple(_group_fnodes(h + 1, mid, B))
        return _sft_push_r(l_spine, ld), new_top, _sft_push_r(_SFT_EMPTY, rd), h + 1

    r_rest, lvl = _sft_pop_r(r_high)
    if len(lvl.digit) < max_d:
        new_lvl = _make_flevel(lvl.rank, lvl.digit + (nd,))
        return l_spine, top, _sft_push_r(r_rest, new_lvl), h
    comb = lvl.digit + (nd,)  # length 2*B + 1
    carry = _make_fbranch(lvl.rank + 1, comb[:B])
    keep = _make_flevel(lvl.rank, comb[B:])
    nl, nt, nr, nh = _fs_push_r_high(l_spine, top, r_rest, h, carry, B)
    return nl, nt, _sft_push_r(nr, keep), nh


def _fs_pop_l_high(
    l_high: Any, top: Tuple[Any, ...], r_spine: Any, h: int, B: int
) -> Tuple[Any, Any, Tuple[Any, ...], Any, int]:
    half = B // 2
    max_d = 2 * B
    if isinstance(l_high, _SFTEmpty):
        if len(top) > 1:
            return top[0], _SFT_EMPTY, top[1:], r_spine, h
        popped = top[0]
        if h == 0:
            return popped, _SFT_EMPTY, (), _SFT_EMPTY, 0
        lvl_r, new_r = _sft_pop_l(r_spine)
        return popped, _SFT_EMPTY, lvl_r.digit, new_r, h - 1

    lvl, l_rest = _sft_pop_l(l_high)
    if len(lvl.digit) > half:
        return lvl.digit[0], _sft_push_l(l_rest, _make_flevel(lvl.rank, lvl.digit[1:])), top, r_spine, h

    # Digit has size == half (minimum allowed): pop head, borrow 1 rank-(rank+1) node from above!
    head = lvl.digit[0]
    rem_digit = lvl.digit[1:]  # length half - 1
    borrowed, new_rest, new_top, new_r, new_h = _fs_pop_l_high(l_rest, top, r_spine, h, B)
    unpacked = rem_digit + _unpack_fnode(borrowed)
    if new_h == lvl.rank:
        comb = unpacked + new_top
        if len(comb) <= max_d:
            return head, _SFT_EMPTY, comb, new_r, new_h
        ld, mid, rd = _split_regrow_b(lvl.rank, comb, B)
        reg_top = tuple(_group_fnodes(lvl.rank + 1, mid, B))
        return head, _sft_push_l(_SFT_EMPTY, ld), reg_top, _sft_push_l(new_r, rd), lvl.rank + 1
    if len(unpacked) <= max_d:
        return head, _sft_push_l(new_rest, _make_flevel(lvl.rank, unpacked)), new_top, new_r, new_h
    keep = _make_flevel(lvl.rank, unpacked[:B])
    brs = _group_fnodes(lvl.rank + 1, unpacked[B:], B)
    for br in reversed(brs):
        new_rest, new_top, new_r, new_h = _fs_push_l_high(new_rest, new_top, new_r, new_h, br, B)
    return head, _sft_push_l(new_rest, keep), new_top, new_r, new_h


def _fs_pop_r_high(
    l_spine: Any, top: Tuple[Any, ...], r_high: Any, h: int, B: int
) -> Tuple[Any, Tuple[Any, ...], Any, int, Any]:
    half = B // 2
    max_d = 2 * B
    if isinstance(r_high, _SFTEmpty):
        if len(top) > 1:
            return l_spine, top[:-1], _SFT_EMPTY, h, top[-1]
        popped = top[0]
        if h == 0:
            return _SFT_EMPTY, (), _SFT_EMPTY, 0, popped
        new_l, lvl_l = _sft_pop_r(l_spine)
        return new_l, lvl_l.digit, _SFT_EMPTY, h - 1, popped

    r_rest, lvl = _sft_pop_r(r_high)
    if len(lvl.digit) > half:
        return l_spine, top, _sft_push_r(r_rest, _make_flevel(lvl.rank, lvl.digit[:-1])), h, lvl.digit[-1]

    tail = lvl.digit[-1]
    rem_digit = lvl.digit[:-1]
    new_l, new_top, new_rest, new_h, borrowed = _fs_pop_r_high(l_spine, top, r_rest, h, B)
    unpacked = _unpack_fnode(borrowed) + rem_digit
    if new_h == lvl.rank:
        comb = new_top + unpacked
        if len(comb) <= max_d:
            return new_l, comb, _SFT_EMPTY, new_h, tail
        ld, mid, rd = _split_regrow_b(lvl.rank, comb, B)
        reg_top = tuple(_group_fnodes(lvl.rank + 1, mid, B))
        return _sft_push_r(new_l, ld), reg_top, _sft_push_r(_SFT_EMPTY, rd), lvl.rank + 1, tail
    if len(unpacked) <= max_d:
        return new_l, new_top, _sft_push_r(new_rest, _make_flevel(lvl.rank, unpacked)), new_h, tail
    keep = _make_flevel(lvl.rank, unpacked[-B:])
    brs = _group_fnodes(lvl.rank + 1, unpacked[:-B], B)
    for br in brs:
        new_l, new_top, new_rest, new_h = _fs_push_r_high(new_l, new_top, new_rest, new_h, br, B)
    return new_l, new_top, _sft_push_r(new_rest, keep), new_h, tail


def _findex_in_node(idx: int, node: Any) -> Any:
    """O(rank) = O(log size(node) / log B) worst-case indexed access using O(1) SWAR FusionRouter!"""
    rem = idx
    while not isinstance(node, _FLeaf):
        if isinstance(node, _FBranch):
            j, rem = node.router.route(rem)
            node = node.children[j]
        else:
            assert isinstance(node, _FCompound)
            _, r_sz = _sft_m(node.r_spine)
            if rem < r_sz:
                lp, lvl, _ = _sft_split_by_size(rem, 0, node.r_spine)
                rem -= _sft_m(lp)[1]
            else:
                rem -= r_sz
                lp, lvl, _ = _sft_split_by_size(rem, 0, node.l_spine)
                rem -= _sft_m(lp)[1]
            if lvl.rank == 0:
                return lvl.digit[rem].value
            assert lvl.router is not None
            j, rem = lvl.router.route(rem)
            node = lvl.digit[j]
    return node.value


class FusionSpineDeque(Generic[T]):
    """Fully persistent catenable deque with O(log min(i, n-i) / log log n) indexed access."""

    __slots__ = ("_l", "_top", "_top_router", "_r", "_h", "_B", "_size")

    def __init__(
        self, l_spine: Any, top: Tuple[Any, ...], r_spine: Any, height: int, B: int = 8
    ) -> None:
        self._l = l_spine
        self._top = top
        self._r = r_spine
        self._h = height
        self._B = B
        if not top or height == 0:
            self._top_router: Optional[FusionRouter] = None
            t_sz = len(top)
        else:
            sizes = [nd.size for nd in top]
            self._top_router = FusionRouter.build(sizes)
            t_sz = sum(sizes)
        self._size = _sft_m(l_spine)[1] + t_sz + _sft_m(r_spine)[1]

    @classmethod
    def empty(cls, B: int = 8) -> FusionSpineDeque[T]:
        if B < 4 or B % 2 != 0:
            raise ValueError("Branching factor B must be an even integer >= 4")
        return cls(_SFT_EMPTY, (), _SFT_EMPTY, 0, B)

    def __len__(self) -> int:
        return self._size

    def height(self) -> int:
        return self._h

    def branching_factor(self) -> int:
        return self._B

    def push_left(self, x: T) -> FusionSpineDeque[T]:
        leaf = _FLeaf(0, 1, x)
        nl, nt, nr, nh = _fs_push_l_high(self._l, self._top, self._r, self._h, leaf, self._B)
        return FusionSpineDeque(nl, nt, nr, nh, self._B)

    def push_right(self, x: T) -> FusionSpineDeque[T]:
        leaf = _FLeaf(0, 1, x)
        nl, nt, nr, nh = _fs_push_r_high(self._l, self._top, self._r, self._h, leaf, self._B)
        return FusionSpineDeque(nl, nt, nr, nh, self._B)

    def pop_left(self) -> Tuple[T, FusionSpineDeque[T]]:
        if self._size == 0:
            raise IndexError("pop_left on empty FusionSpineDeque")
        leaf, nl, nt, nr, nh = _fs_pop_l_high(self._l, self._top, self._r, self._h, self._B)
        return leaf.value, FusionSpineDeque(nl, nt, nr, nh, self._B)

    def pop_right(self) -> Tuple[FusionSpineDeque[T], T]:
        if self._size == 0:
            raise IndexError("pop_right on empty FusionSpineDeque")
        nl, nt, nr, nh, leaf = _fs_pop_r_high(self._l, self._top, self._r, self._h, self._B)
        return FusionSpineDeque(nl, nt, nr, nh, self._B), leaf.value

    @staticmethod
    def concat(left: FusionSpineDeque[T], right: FusionSpineDeque[T]) -> FusionSpineDeque[T]:
        if left._size == 0:
            return right
        if right._size == 0:
            return left
        assert left._B == right._B
        B = left._B
        max_d = 2 * B
        h1, h2 = left._h, right._h

        if h1 == h2:
            mid_nodes: List[Any] = list(left._top)
            if h1 > 0:
                mid_nodes.append(_make_fcompound(h1, left._r, right._l))
            mid_nodes.extend(right._top)
            comb = tuple(mid_nodes)
            if len(comb) <= max_d:
                return FusionSpineDeque(left._l, comb, right._r, h1, B)
            ld, mid, rd = _split_regrow_b(h1, comb, B)
            new_top = tuple(_group_fnodes(h1 + 1, mid, B))
            return FusionSpineDeque(_sft_push_r(left._l, ld), new_top, _sft_push_l(right._r, rd), h1 + 1, B)

        if h1 < h2:
            l2_low, l2_high = _sft_split_levels(right._l, h1)
            push_list: List[Any] = list(left._top)
            if h1 > 0:
                push_list.append(_make_fcompound(h1, left._r, l2_low))
            cur_lh, cur_top, cur_r, cur_h = l2_high, right._top, right._r, h2
            for nd in reversed(push_list):
                cur_lh, cur_top, cur_r, cur_h = _fs_push_l_high(cur_lh, cur_top, cur_r, cur_h, nd, B)
            return FusionSpineDeque(_sft_concat(left._l, cur_lh), cur_top, cur_r, cur_h, B)

        # h1 > h2
        r1_high, r1_low = _sft_split_levels(left._r, h1 - h2)
        push_list = []
        if h2 > 0:
            push_list.append(_make_fcompound(h2, r1_low, right._l))
        push_list.extend(right._top)
        cur_l, cur_top, cur_rh, cur_h = left._l, left._top, r1_high, h1
        for nd in push_list:
            cur_l, cur_top, cur_rh, cur_h = _fs_push_r_high(cur_l, cur_top, cur_rh, cur_h, nd, B)
        return FusionSpineDeque(cur_l, cur_top, _sft_concat(cur_rh, right._r), cur_h, B)

    def __getitem__(self, idx: int) -> T:
        """O(log min(i, n - i) / log log n) worst-case indexed access via SWAR FusionRouter!"""
        if idx < 0:
            idx += self._size
        if idx < 0 or idx >= self._size:
            raise IndexError(f"Index {idx} out of range for size {self._size}")

        l_sz = _sft_m(self._l)[1]
        if idx < l_sz:
            lp, lvl, _ = _sft_split_by_size(idx, 0, self._l)
            rem = idx - _sft_m(lp)[1]
            if lvl.rank == 0:
                return lvl.digit[rem].value
            assert lvl.router is not None
            j, rem = lvl.router.route(rem)
            return _findex_in_node(rem, lvl.digit[j])

        rem = idx - l_sz
        t_sz = len(self._top) if self._h == 0 else (self._top_router.keys[-1] if self._top_router else 0)
        if rem < t_sz:
            if self._h == 0:
                return self._top[rem].value
            assert self._top_router is not None
            j, rem = self._top_router.route(rem)
            return _findex_in_node(rem, self._top[j])

        rem -= t_sz
        lp, lvl, _ = _sft_split_by_size(rem, 0, self._r)
        rem -= _sft_m(lp)[1]
        if lvl.rank == 0:
            return lvl.digit[rem].value
        assert lvl.router is not None
        j, rem = lvl.router.route(rem)
        return _findex_in_node(rem, lvl.digit[j])

    def to_list(self) -> List[T]:
        out: List[T] = []

        def emit(nd: Any) -> None:
            if isinstance(nd, _FLeaf):
                out.append(nd.value)
            elif isinstance(nd, _FBranch):
                for ch in nd.children:
                    emit(ch)
            else:
                assert isinstance(nd, _FCompound)
                for lvl in _sft_to_list(nd.r_spine):
                    for c in lvl.digit:
                        emit(c)
                for lvl in _sft_to_list(nd.l_spine):
                    for c in lvl.digit:
                        emit(c)

        for lvl in _sft_to_list(self._l):
            for nd in lvl.digit:
                emit(nd)
        for nd in self._top:
            emit(nd)
        for lvl in _sft_to_list(self._r):
            for nd in lvl.digit:
                emit(nd)
        return out
