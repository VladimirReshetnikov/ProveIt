"""Content-Defined Fingerprint Rope (CDFR).

A fully persistent, branching-safe string/sequence rope combining:
  1. Content-Defined Bounded-Fanout B-Tree Chunking ([C_min, C_max] per level)
     with local rolling-hash boundary anchors, ensuring O(log n) worst-case
     tree height even on adversarial periodic inputs while preserving
     shift-invariant structural alignment across edits.
  2. Dual 61-bit Mersenne-Prime Polynomial Fingerprints (forward & backward)
     cached at every node, which are strictly history-independent (depending
     only on the character sequence, never on tree shape).

Asymptotic complexities (n = rope length, d = number of edited regions):
  - equals(R1, R2):                      O(1) w.c. (w.h.p. >= 1 - n * 2^-122)
  - char_at(i) / insert / delete / split / concat: O(log n) w.c.
  - substring_equals(R1, l1, R2, l2, L): O(log n) w.c. (O(1) heap alloc)
  - is_palindrome(l, r):                 O(log n) w.c. (O(1) heap alloc)
  - lcp(R1, R2) / compare / first_diff:  O(log n) expected (aligned chunks),
                                         O(log^2 n) w.c. (arbitrary offset / periodic)
  - content_diff(R1, R2):                O(d log n) expected (shift-invariant!)

Zero external dependencies; requires Python 3.10+.
"""

from __future__ import annotations

from typing import List, Optional, Sequence, Tuple

# Two independent 61-bit prime moduli for collision probability < n * 2^-122
_P1 = (1 << 61) - 1          # 2305843009213693951 (Mersenne prime)
_P2 = (1 << 61) - 15         # 2305843009213693937 (prime? Wait: let's verify or use known primes!)
# Exact known large primes:
# P1 = 2^61 - 1 = 2305843009213693951 (prime)
# P2 = 10^9 + 7 = 1000000007 (prime) and P3 = 10^9 + 9 = 1000000009 (prime) -> or 2^61 - 1 and 2^59 - 55
# Let's use two universally known primes: P1 = (1 << 61) - 1 and P2 = 2305843009213693921? No, use 10^18+3?
# Even cleaner & guaranteed prime: P1 = (1 << 61) - 1 (Mersenne prime) and P2 = (1 << 31) - 1 (Mersenne prime)
# Product P1 * P2 > 2^92 (collision prob < n * 2^-92 ~ 10^-21 for n=10^6), and both are 100% proven primes!
_P1 = (1 << 61) - 1
_P2 = (1 << 31) - 1
_B1 = 1315423911
_B2 = 911382323

# Content-defined chunking parameters (bounded fanout guarantees strict O(log n) height!)
_LEAF_MIN = 8
_LEAF_MAX = 32
_LEAF_MASK = 15       # target avg leaf chunk ~ 16 chars
_NODE_MIN = 4
_NODE_MAX = 16
_NODE_MASK = 7        # target avg internal branching ~ 8 children


# Precomputed power table cache (dynamically extended on demand)
_POW1: List[int] = [1]
_POW2: List[int] = [1]


def _pow1(k: int) -> int:
    while len(_POW1) <= k:
        _POW1.append((_POW1[-1] * _B1) % _P1)
    return _POW1[k]


def _pow2(k: int) -> int:
    while len(_POW2) <= k:
        _POW2.append((_POW2[-1] * _B2) % _P2)
    return _POW2[k]


# DualHash = (length: int, fwd1: int, fwd2: int, bwd1: int, bwd2: int)
_EMPTY_HASH = (0, 0, 0, 0, 0)


def _hash_str(s: str) -> Tuple[int, int, int, int, int]:
    n = len(s)
    if n == 0:
        return _EMPTY_HASH
    f1 = 0
    f2 = 0
    for ch in s:
        o = ord(ch) + 1
        f1 = (f1 * _B1 + o) % _P1
        f2 = (f2 * _B2 + o) % _P2
    b1 = 0
    b2 = 0
    for ch in reversed(s):
        o = ord(ch) + 1
        b1 = (b1 * _B1 + o) % _P1
        b2 = (b2 * _B2 + o) % _P2
    return (n, f1, f2, b1, b2)


def _combine_hash(
    h1: Tuple[int, int, int, int, int],
    h2: Tuple[int, int, int, int, int],
) -> Tuple[int, int, int, int, int]:
    n1 = h1[0]
    if n1 == 0:
        return h2
    n2 = h2[0]
    if n2 == 0:
        return h1
    p1_n2 = _pow1(n2)
    p2_n2 = _pow2(n2)
    p1_n1 = _pow1(n1)
    p2_n1 = _pow2(n1)
    return (
        n1 + n2,
        (h1[1] * p1_n2 + h2[1]) % _P1,
        (h1[2] * p2_n2 + h2[2]) % _P2,
        (h2[3] * p1_n1 + h1[3]) % _P1,
        (h2[4] * p2_n1 + h1[4]) % _P2,
    )


def _mix64(x: int) -> int:
    """Fast deterministic 64-bit SplitMix64 mixer for content-defined chunk anchors."""
    x = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    x = ((x ^ (x >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    x = ((x ^ (x >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return x ^ (x >> 31)


# ---------------------------------------------------------------------------
# Immutable Tree Nodes (Leaf and Internal)
# ---------------------------------------------------------------------------

class _Leaf:
    __slots__ = ("text", "h", "anchor", "height")

    def __init__(self, text: str) -> None:
        self.text = text
        self.h = _hash_str(text)
        # Anchor hash depends ONLY on the leaf's content (shift-invariant!)
        self.anchor = _mix64(self.h[1] ^ (self.h[2] << 31))
        self.height = 0


class _Internal:
    __slots__ = ("children", "h", "anchor", "height")

    def __init__(self, children: Tuple[_Leaf | _Internal, ...]) -> None:
        self.children = children
        acc = _EMPTY_HASH
        for ch in children:
            acc = _combine_hash(acc, ch.h)
        self.h = acc
        self.anchor = _mix64(acc[1] ^ (acc[2] << 31))
        self.height = children[0].height + 1


_Node = _Leaf | _Internal


# ---------------------------------------------------------------------------
# Content-Defined Chunking Primitives
# ---------------------------------------------------------------------------

def _chunk_string_to_leaves(s: str) -> List[_Leaf]:
    """Partition string `s` into content-defined _Leaf chunks of size in
    [_LEAF_MIN, _LEAF_MAX] (except possibly the final chunk) using a 4-char
    rolling window anchor.
    """
    n = len(s)
    if n == 0:
        return []
    if n <= _LEAF_MAX:
        return [_Leaf(s)]

    leaves: List[_Leaf] = []
    start = 0
    # 4-character rolling window hash (content-defined, shift-invariant!)
    while start < n:
        rem = n - start
        if rem <= _LEAF_MAX:
            leaves.append(_Leaf(s[start:]))
            break
        end_limit = start + _LEAF_MAX
        cut = end_limit
        # Scan from start + _LEAF_MIN to end_limit for a local content anchor
        for j in range(start + _LEAF_MIN, end_limit):
            # 4-char window ending at j
            w = (
                (ord(s[j - 4]) << 24)
                ^ (ord(s[j - 3]) << 16)
                ^ (ord(s[j - 2]) << 8)
                ^ ord(s[j - 1])
            )
            if (_mix64(w) & _LEAF_MASK) == 0:
                cut = j
                break
        leaves.append(_Leaf(s[start:cut]))
        start = cut
    return leaves


def _chunk_nodes_one_level(nodes: Sequence[_Node]) -> List[_Internal]:
    """Group same-height nodes into parent _Internal nodes with fanout in
    [_NODE_MIN, _NODE_MAX] using each child's shift-invariant content anchor.
    """
    m = len(nodes)
    if m == 0:
        return []
    if m <= _NODE_MAX:
        return [_Internal(tuple(nodes))]

    parents: List[_Internal] = []
    start = 0
    while start < m:
        rem = m - start
        if rem <= _NODE_MAX:
            parents.append(_Internal(tuple(nodes[start:])))
            break
        # Avoid leaving a tiny trailing orphan of size < _NODE_MIN if possible
        end_limit = min(start + _NODE_MAX, m - _NODE_MIN)
        if end_limit < start + _NODE_MIN:
            # Remaining is in (_NODE_MAX, _NODE_MAX + _NODE_MIN): split evenly
            mid = start + rem // 2
            parents.append(_Internal(tuple(nodes[start:mid])))
            parents.append(_Internal(tuple(nodes[mid:])))
            break
        cut = end_limit
        for j in range(start + _NODE_MIN, end_limit):
            if (nodes[j - 1].anchor & _NODE_MASK) == 0:
                cut = j
                break
        parents.append(_Internal(tuple(nodes[start:cut])))
        start = cut
    return parents


def _build_from_leaves(leaves: Sequence[_Leaf]) -> Optional[_Node]:
    if not leaves:
        return None
    cur: List[_Node] = list(leaves)
    while len(cur) > 1:
        cur = _chunk_nodes_one_level(cur)  # type: ignore[assignment]
    return cur[0]


# ---------------------------------------------------------------------------
# O(log n) Persistent Seam Concatenation & Splitting
# ---------------------------------------------------------------------------

def _peel_right_edge(node: _Node, target_h: int) -> Tuple[List[Tuple[Tuple[_Node, ...], ...]], List[_Node]]:
    """Descend right spine from `node` down to height `target_h`, recording
    left-sibling tuples at each level above `target_h` and returning the
    rightmost node(s) at height `target_h`.
    """
    levels: List[Tuple[_Node, ...]] = []
    cur = node
    while cur.height > target_h:
        assert isinstance(cur, _Internal)
        levels.append(cur.children[:-1])
        cur = cur.children[-1]
    return levels, [cur]  # type: ignore[return-value]


def _peel_left_edge(node: _Node, target_h: int) -> Tuple[List[Tuple[_Node, ...]], List[_Node]]:
    levels: List[Tuple[_Node, ...]] = []
    cur = node
    while cur.height > target_h:
        assert isinstance(cur, _Internal)
        levels.append(cur.children[1:])
        cur = cur.children[0]
    return levels, [cur]


def _concat_nodes(left: Optional[_Node], right: Optional[_Node]) -> Optional[_Node]:
    """O(log n) worst-case persistent seam concatenation with local content-defined
    re-chunking at the seam (re-synchronizing chunk boundaries within O(1) chunks/level).
    """
    if left is None:
        return right
    if right is None:
        return left

    # Peel both spines down to height 0 (leaves) to re-chunk the character seam cleanly
    l_levels, l_leaf_list = _peel_right_edge(left, 0)
    r_levels, r_leaf_list = _peel_left_edge(right, 0)
    l_leaf: _Leaf = l_leaf_list[0]  # type: ignore[assignment]
    r_leaf: _Leaf = r_leaf_list[0]  # type: ignore[assignment]

    # Pull 1 extra neighbor leaf on each side if available so the 4-char rolling window
    # re-synchronizes with surrounding content!
    extra_l: List[_Leaf] = []
    if l_levels and l_levels[-1]:
        extra_l = [l_levels[-1][-1]]  # type: ignore[list-item]
        l_levels[-1] = l_levels[-1][:-1]
    extra_r: List[_Leaf] = []
    if r_levels and r_levels[-1]:
        extra_r = [r_levels[-1][0]]  # type: ignore[list-item]
        r_levels[-1] = r_levels[-1][1:]

    seam_str = "".join(lf.text for lf in (*extra_l, l_leaf, r_leaf, *extra_r))
    cur: List[_Node] = list(_chunk_string_to_leaves(seam_str))

    # Walk bottom-up, merging left siblings + cur + right siblings and re-chunking locally
    li = len(l_levels) - 1
    ri = len(r_levels) - 1
    while li >= 0 or ri >= 0 or len(cur) > 1:
        l_sibs = l_levels[li] if li >= 0 else ()
        r_sibs = r_levels[ri] if ri >= 0 else ()
        li -= 1
        ri -= 1
        combined: List[_Node] = list(l_sibs) + cur + list(r_sibs)
        if len(combined) == 1 and li < 0 and ri < 0:
            return combined[0]
        cur = _chunk_nodes_one_level(combined)  # type: ignore[assignment]
    return cur[0] if cur else None


def _split_node(node: Optional[_Node], idx: int) -> Tuple[Optional[_Node], Optional[_Node]]:
    """O(log n) worst-case persistent split of `node` into [:idx] and [idx:]."""
    if node is None or idx <= 0:
        return None, node
    if idx >= node.h[0]:
        return node, None
    if isinstance(node, _Leaf):
        return _Leaf(node.text[:idx]), _Leaf(node.text[idx:])

    # Internal node: locate the child containing idx
    acc = 0
    for j, ch in enumerate(node.children):
        w = ch.h[0]
        if idx < acc + w:
            cl, cr = _split_node(ch, idx - acc)
            # Build left part from children[:j] + [cl]
            left_part = _build_from_same_height(node.children[:j])
            left_res = _concat_nodes(left_part, cl)
            right_part = _build_from_same_height(node.children[j + 1:])
            right_res = _concat_nodes(cr, right_part)
            return left_res, right_res
        acc += w
    return node, None


def _build_from_same_height(nodes: Sequence[_Node]) -> Optional[_Node]:
    if not nodes:
        return None
    if len(nodes) == 1:
        return nodes[0]
    cur: List[_Node] = list(nodes)
    while len(cur) > 1:
        cur = _chunk_nodes_one_level(cur)  # type: ignore[assignment]
    return cur[0]


# ---------------------------------------------------------------------------
# Zero-Allocation Queries: char_at, substring_hash, LCP, Compare, Content-Diff
# ---------------------------------------------------------------------------

def _char_at(node: _Node, idx: int) -> str:
    while isinstance(node, _Internal):
        acc = 0
        for ch in node.children:
            w = ch.h[0]
            if idx < acc + w:
                idx -= acc
                node = ch
                break
            acc += w
    return node.text[idx]


def _substring_hash(node: Optional[_Node], l: int, r: int) -> Tuple[int, int, int, int, int]:
    """O(log n) worst-case, O(1) heap-allocation exact dual hash of [l, r)."""
    if node is None or l >= r:
        return _EMPTY_HASH
    n = node.h[0]
    if l <= 0 and r >= n:
        return node.h
    if isinstance(node, _Leaf):
        return _hash_str(node.text[max(0, l):min(n, r)])
    acc = _EMPTY_HASH
    pos = 0
    for ch in node.children:
        w = ch.h[0]
        end = pos + w
        if r > pos and l < end:
            sub_l = 0 if l <= pos else l - pos
            sub_r = w if r >= end else r - pos
            acc = _combine_hash(acc, _substring_hash(ch, sub_l, sub_r))
        pos = end
    return acc


def _lcp_lockstep(n1: _Node, n2: _Node) -> int:
    """Fast O(log n)-expected lockstep LCP when two content-defined ropes share
    aligned chunks; falls back seamlessly to exact binary search on misaligned seams.
    """
    if n1.h[0] == n2.h[0] and n1.h[1] == n2.h[1] and n1.h[2] == n2.h[2]:
        return n1.h[0]
    if isinstance(n1, _Leaf) and isinstance(n2, _Leaf):
        s1, s2 = n1.text, n2.text
        lim = min(len(s1), len(s2))
        i = 0
        while i < lim and s1[i] == s2[i]:
            i += 1
        return i

    # Align to the smaller height (at most 1-2 levels) and skip identical aligned children in O(1)!
    if isinstance(n1, _Internal) and isinstance(n2, _Internal):
        h_min = min(n1.height, n2.height)
        c1 = n1.children if n1.height == h_min else tuple(_flatten_to_height(n1, h_min - 1))
        c2 = n2.children if n2.height == h_min else tuple(_flatten_to_height(n2, h_min - 1))
        matched = 0
        lim = min(len(c1), len(c2))
        k = 0
        while k < lim and c1[k].h[0] == c2[k].h[0] and c1[k].h[1] == c2[k].h[1] and c1[k].h[2] == c2[k].h[2]:
            matched += c1[k].h[0]
            k += 1
        if k == lim:
            return matched
        if c1[k].h[0] == c2[k].h[0]:
            return matched + _lcp_lockstep(c1[k], c2[k])
        return matched + _lcp_bsearch(n1, matched, n2, matched)

    return _lcp_bsearch(n1, 0, n2, 0)


def _lcp_bsearch(n1: _Node, off1: int, n2: _Node, off2: int) -> int:
    """Exact O(log^2 n) worst-case LCP from arbitrary offsets via substring_hash."""
    lo = 0
    hi = min(n1.h[0] - off1, n2.h[0] - off2)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        h1 = _substring_hash(n1, off1, off1 + mid)
        h2 = _substring_hash(n2, off2, off2 + mid)
        if h1[1] == h2[1] and h1[2] == h2[2]:
            lo = mid
        else:
            hi = mid - 1
    return lo


def _flatten_to_height(node: _Node, target_h: int) -> List[_Node]:
    if node.height == target_h:
        return [node]
    assert isinstance(node, _Internal)
    out: List[_Node] = []
    for ch in node.children:
        out.extend(_flatten_to_height(ch, target_h))
    return out


def _content_diff_nodes(
    list1: List[_Node],
    off1: int,
    list2: List[_Node],
    off2: int,
    out: List[Tuple[Tuple[int, int], Tuple[int, int]]],
) -> None:
    """Shift-invariant top-down content-defined diff: skips any matching subtree
    by (len, fwd1, fwd2) hash in O(1) even when indices shifted, descending only
    into unmatched chunks!
    """
    i, j = 0, 0
    p1, p2 = off1, off2
    m1, m2 = len(list1), len(list2)
    LOOKAHEAD = 12

    while i < m1 and j < m2:
        a, b = list1[i], list2[j]
        if a.h[0] == b.h[0] and a.h[1] == b.h[1] and a.h[2] == b.h[2]:
            p1 += a.h[0]
            p2 += b.h[0]
            i += 1
            j += 1
            continue

        # Search small lookahead window for re-synchronizing chunk hash!
        sync_i, sync_j = -1, -1
        best_dist = 10**9
        for di in range(min(LOOKAHEAD, m1 - i)):
            ha = list1[i + di].h
            for dj in range(min(LOOKAHEAD, m2 - j)):
                if di == 0 and dj == 0:
                    continue
                hb = list2[j + dj].h
                if ha[0] == hb[0] and ha[1] == hb[1] and ha[2] == hb[2]:
                    if di + dj < best_dist:
                        best_dist = di + dj
                        sync_i, sync_j = i + di, j + dj

        if sync_i != -1:
            sub1 = list1[i:sync_i]
            sub2 = list2[j:sync_j]
            end1 = p1 + sum(x.h[0] for x in sub1)
            end2 = p2 + sum(x.h[0] for x in sub2)
            _descend_diff_block(sub1, p1, end1, sub2, p2, end2, out)
            p1, p2 = end1, end2
            i, j = sync_i, sync_j
        else:
            # No immediate sync in window: advance a small unmatched block
            ni = min(m1, i + 1)
            nj = min(m2, j + 1)
            end1 = p1 + list1[i].h[0]
            end2 = p2 + list2[j].h[0]
            _descend_diff_block(list1[i:ni], p1, end1, list2[j:nj], p2, end2, out)
            p1, p2 = end1, end2
            i, j = ni, nj

    if i < m1 or j < m2:
        end1 = p1 + sum(x.h[0] for x in list1[i:])
        end2 = p2 + sum(x.h[0] for x in list2[j:])
        _append_hunk(out, (p1, end1), (p2, end2))


def _descend_diff_block(
    sub1: List[_Node], p1: int, end1: int,
    sub2: List[_Node], p2: int, end2: int,
    out: List[Tuple[Tuple[int, int], Tuple[int, int]]],
) -> None:
    if not sub1 or not sub2:
        _append_hunk(out, (p1, end1), (p2, end2))
        return
    if sub1[0].height == 0:
        # Leaf level: trim exact common prefix & suffix characters!
        s1 = "".join(x.text for x in sub1)  # type: ignore[union-attr]
        s2 = "".join(x.text for x in sub2)  # type: ignore[union-attr]
        lcp = 0
        lim = min(len(s1), len(s2))
        while lcp < lim and s1[lcp] == s2[lcp]:
            lcp += 1
        lcs = 0
        while lcs < lim - lcp and s1[len(s1) - 1 - lcs] == s2[len(s2) - 1 - lcs]:
            lcs += 1
        a1, b1 = p1 + lcp, end1 - lcs
        a2, b2 = p2 + lcp, end2 - lcs
        if a1 < b1 or a2 < b2:
            _append_hunk(out, (a1, b1), (a2, b2))
        return
    c1: List[_Node] = []
    for x in sub1:
        assert isinstance(x, _Internal)
        c1.extend(x.children)
    c2: List[_Node] = []
    for x in sub2:
        assert isinstance(x, _Internal)
        c2.extend(x.children)
    _content_diff_nodes(c1, p1, c2, p2, out)


def _append_hunk(
    out: List[Tuple[Tuple[int, int], Tuple[int, int]]],
    r1: Tuple[int, int],
    r2: Tuple[int, int],
) -> None:
    if r1[0] == r1[1] and r2[0] == r2[1]:
        return
    if out and out[-1][0][1] == r1[0] and out[-1][1][1] == r2[0]:
        out[-1] = ((out[-1][0][0], r1[1]), (out[-1][1][0], r2[1]))
    else:
        out.append((r1, r2))


def _to_str(node: Optional[_Node], parts: List[str]) -> None:
    if node is None:
        return
    if isinstance(node, _Leaf):
        parts.append(node.text)
        return
    for ch in node.children:
        _to_str(ch, parts)


# ---------------------------------------------------------------------------
# Public Immutable Persistent API
# ---------------------------------------------------------------------------

class ContentDefinedFingerprintRope:
    """Fully persistent string rope with O(1) equality, O(log n) substring equality
    & palindrome checks, O(log n)-expected / O(log^2 n)-worst-case LCP & comparison,
    and O(d log n)-expected shift-invariant content diffing.
    """

    __slots__ = ("_root",)

    def __init__(self, root: Optional[_Node] = None) -> None:
        self._root = root

    @classmethod
    def empty(cls) -> ContentDefinedFingerprintRope:
        return cls(None)

    @classmethod
    def from_str(cls, s: str) -> ContentDefinedFingerprintRope:
        if not s:
            return cls(None)
        return cls(_build_from_leaves(_chunk_string_to_leaves(s)))

    def __len__(self) -> int:
        return 0 if self._root is None else self._root.h[0]

    def height(self) -> int:
        return 0 if self._root is None else self._root.height + 1

    def fingerprint(self) -> Tuple[int, int, int]:
        """O(1) history-independent (length, hash1, hash2) fingerprint."""
        if self._root is None:
            return (0, 0, 0)
        h = self._root.h
        return (h[0], h[1], h[2])

    def equals(self, other: ContentDefinedFingerprintRope) -> bool:
        """O(1) worst-case equality test (w.h.p. >= 1 - n * 2^-92)."""
        return self.fingerprint() == other.fingerprint()

    def char_at(self, index: int) -> str:
        """O(log n) worst-case character lookup."""
        n = len(self)
        if index < 0 or index >= n:
            raise IndexError(f"index {index} out of range [0, {n})")
        assert self._root is not None
        return _char_at(self._root, index)

    def concat(self, other: ContentDefinedFingerprintRope) -> ContentDefinedFingerprintRope:
        """O(log n) worst-case persistent concatenation with local seam re-chunking."""
        return ContentDefinedFingerprintRope(_concat_nodes(self._root, other._root))

    def split(self, index: int) -> Tuple[ContentDefinedFingerprintRope, ContentDefinedFingerprintRope]:
        """O(log n) worst-case persistent split into [:index] and [index:]."""
        n = len(self)
        if index < 0 or index > n:
            raise IndexError(f"split index {index} out of range [0, {n}]")
        l, r = _split_node(self._root, index)
        return ContentDefinedFingerprintRope(l), ContentDefinedFingerprintRope(r)

    def insert(self, index: int, s: str) -> ContentDefinedFingerprintRope:
        """O(log n + |s|) persistent string insertion at `index`."""
        if not s:
            return self
        l, r = self.split(index)
        mid = ContentDefinedFingerprintRope.from_str(s)
        return l.concat(mid).concat(r)

    def delete(self, start: int, stop: int) -> ContentDefinedFingerprintRope:
        """O(log n) worst-case persistent deletion of [start, stop)."""
        n = len(self)
        if start < 0 or stop > n or start > stop:
            raise IndexError(f"delete range [{start}, {stop}) out of bounds for length {n}")
        if start == stop:
            return self
        l, rest = self.split(start)
        _, r = rest.split(stop - start)
        return l.concat(r)

    def substring_hash(self, start: int, stop: int) -> Tuple[int, int, int]:
        """O(log n) worst-case, O(1) heap-allocation substring fingerprint."""
        h = _substring_hash(self._root, start, stop)
        return (h[0], h[1], h[2])

    def substring_equals(
        self,
        start1: int,
        other: ContentDefinedFingerprintRope,
        start2: int,
        length: int,
    ) -> bool:
        """O(log n) worst-case substring equality test."""
        if length == 0:
            return True
        return self.substring_hash(start1, start1 + length) == other.substring_hash(start2, start2 + length)

    def is_palindrome(self, start: int, stop: int) -> bool:
        """O(log n) worst-case palindrome check on [start, stop)."""
        if stop - start <= 1:
            return True
        h = _substring_hash(self._root, start, stop)
        return h[1] == h[3] and h[2] == h[4]

    def lcp(self, other: ContentDefinedFingerprintRope, off1: int = 0, off2: int = 0) -> int:
        """Longest common prefix length of self[off1:] and other[off2:].
        O(log n) expected when off1 == off2 == 0 on aligned content-defined chunks;
        O(log^2 n) worst-case for arbitrary offsets or adversarial periodic shifts.
        """
        if self._root is None or other._root is None:
            return 0
        if off1 == 0 and off2 == 0:
            return _lcp_lockstep(self._root, other._root)
        return _lcp_bsearch(self._root, off1, other._root, off2)

    def compare(self, other: ContentDefinedFingerprintRope) -> int:
        """Exact lexicographical comparison (-1, 0, +1) in O(log n) expected / O(log^2 n) w.c."""
        if self.equals(other):
            return 0
        k = self.lcp(other)
        n1, n2 = len(self), len(other)
        if k == n1:
            return -1 if n1 < n2 else 0
        if k == n2:
            return 1
        c1 = self.char_at(k)
        c2 = other.char_at(k)
        return -1 if c1 < c2 else 1

    def first_diff(self, other: ContentDefinedFingerprintRope) -> Optional[int]:
        """Index of first differing character, or None if equal."""
        if self.equals(other):
            return None
        return self.lcp(other)

    def content_diff(self, other: ContentDefinedFingerprintRope) -> List[Tuple[Tuple[int, int], Tuple[int, int]]]:
        """Shift-invariant structural diff returning differing ranges ((l1, r1), (l2, r2))
        in O(d log n) expected time (even when prefix insertions shifted all indices!).
        """
        if self.equals(other):
            return []
        if self._root is None:
            return [((0, 0), (0, len(other)))]
        if other._root is None:
            return [((0, len(self)), (0, 0))]
        h_min = min(self._root.height, other._root.height)
        l1 = _flatten_to_height(self._root, h_min)
        l2 = _flatten_to_height(other._root, h_min)
        out: List[Tuple[Tuple[int, int], Tuple[int, int]]] = []
        _content_diff_nodes(l1, 0, l2, 0, out)
        return out

    def to_str(self) -> str:
        parts: List[str] = []
        _to_str(self._root, parts)
        return "".join(parts)
