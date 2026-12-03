"""Persistent Klee-Gap Interval Tree (PKGIT).

A fully persistent, dynamic-coordinate interval aggregation and gap-search
data structure built on a path-copied elementary-segment AVL tree with
reference-counted endpoint coalescing and a shift-invariant minimum-coverage
gap monoid.

Asymptotic complexities (n = number of active intervals, dynamic coordinates):
  - insert(l, r, w) / delete(l, r, w):        O(log n) worst-case (tree size <= 2n - 1)
  - klee_measure() (total union length):      O(1) worst-case
  - peak_overlap() (max weight & witness):    O(1) worst-case
  - longest_free_gap() (inside span):         O(1) worst-case
  - stab_count(x) / stab_weight(x):           O(log n) worst-case
  - klee_measure_range(a, b):                 O(log n) worst-case
  - peak_overlap_range(a, b):                 O(log n) worst-case
  - longest_free_gap_range(a, b):             O(log n) worst-case
  - earliest_free_slot(a, b, min_len):        O(log n) worst-case
  - earliest_min_conflict_slot(a, b, min_len):O(log n) worst-case

Zero external dependencies; requires Python 3.10+.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Optional, Tuple


@dataclass(frozen=True, slots=True)
class GapSummary:
    """Shift-invariant minimum-coverage + peak-weight monoid summary over [lo, hi)."""
    lo: float
    hi: float
    total_len: float
    min_cov: int
    min_cov_len: float
    min_cov_prefix_gap: float
    min_cov_suffix_gap: float
    min_cov_max_gap: float
    min_cov_gap_start: float
    max_weight: float
    max_weight_witness: float

    @property
    def covered_len(self) -> float:
        if self.total_len <= 0.0:
            return 0.0
        return (self.total_len - self.min_cov_len) if self.min_cov == 0 else self.total_len


def _shift_summary(s: GapSummary, dc: int, dw: float) -> GapSummary:
    """Apply uniform additive shift (dc, dw) in O(1).
    Crucially, min_cov_len, prefix/suffix/max gaps, gap_start, and max_weight_witness
    are ALL strictly invariant under uniform additive shifts!
    """
    if dc == 0 and dw == 0.0:
        return s
    return GapSummary(
        lo=s.lo,
        hi=s.hi,
        total_len=s.total_len,
        min_cov=s.min_cov + dc,
        min_cov_len=s.min_cov_len,
        min_cov_prefix_gap=s.min_cov_prefix_gap,
        min_cov_suffix_gap=s.min_cov_suffix_gap,
        min_cov_max_gap=s.min_cov_max_gap,
        min_cov_gap_start=s.min_cov_gap_start,
        max_weight=s.max_weight + dw,
        max_weight_witness=s.max_weight_witness,
    )


def _combine_summary(left: GapSummary, right: GapSummary) -> GapSummary:
    """Associative combination of adjacent summaries [lo1, mid) and [mid, hi2)."""
    total_len = left.total_len + right.total_len
    if left.max_weight >= right.max_weight:
        mw = left.max_weight
        mww = left.max_weight_witness
    else:
        mw = right.max_weight
        mww = right.max_weight_witness

    if left.min_cov < right.min_cov:
        return GapSummary(
            lo=left.lo,
            hi=right.hi,
            total_len=total_len,
            min_cov=left.min_cov,
            min_cov_len=left.min_cov_len,
            min_cov_prefix_gap=left.min_cov_prefix_gap,
            min_cov_suffix_gap=0.0,
            min_cov_max_gap=left.min_cov_max_gap,
            min_cov_gap_start=left.min_cov_gap_start,
            max_weight=mw,
            max_weight_witness=mww,
        )
    if right.min_cov < left.min_cov:
        return GapSummary(
            lo=left.lo,
            hi=right.hi,
            total_len=total_len,
            min_cov=right.min_cov,
            min_cov_len=right.min_cov_len,
            min_cov_prefix_gap=0.0,
            min_cov_suffix_gap=right.min_cov_suffix_gap,
            min_cov_max_gap=right.min_cov_max_gap,
            min_cov_gap_start=right.min_cov_gap_start,
            max_weight=mw,
            max_weight_witness=mww,
        )
    # Equal min_cov: gaps can merge across the boundary!
    pref = (
        left.total_len + right.min_cov_prefix_gap
        if left.min_cov_prefix_gap >= left.total_len
        else left.min_cov_prefix_gap
    )
    suff = (
        right.total_len + left.min_cov_suffix_gap
        if right.min_cov_suffix_gap >= right.total_len
        else right.min_cov_suffix_gap
    )
    cross_gap = left.min_cov_suffix_gap + right.min_cov_prefix_gap
    cross_start = left.hi - left.min_cov_suffix_gap

    # Pick longest gap (ties broken by earliest start coordinate!)
    best_gap = left.min_cov_max_gap
    best_start = left.min_cov_gap_start
    if cross_gap > best_gap or (cross_gap == best_gap and cross_gap > 0.0 and cross_start < best_start):
        best_gap = cross_gap
        best_start = cross_start
    if right.min_cov_max_gap > best_gap or (
        right.min_cov_max_gap == best_gap and right.min_cov_max_gap > 0.0 and right.min_cov_gap_start < best_start
    ):
        best_gap = right.min_cov_max_gap
        best_start = right.min_cov_gap_start

    return GapSummary(
        lo=left.lo,
        hi=right.hi,
        total_len=total_len,
        min_cov=left.min_cov,
        min_cov_len=left.min_cov_len + right.min_cov_len,
        min_cov_prefix_gap=pref,
        min_cov_suffix_gap=suff,
        min_cov_max_gap=best_gap,
        min_cov_gap_start=best_start,
        max_weight=mw,
        max_weight_witness=mww,
    )


def _leaf_summary(lo: float, hi: float, cov: int, weight: float) -> GapSummary:
    length = hi - lo
    return GapSummary(
        lo=lo,
        hi=hi,
        total_len=length,
        min_cov=cov,
        min_cov_len=length,
        min_cov_prefix_gap=length,
        min_cov_suffix_gap=length,
        min_cov_max_gap=length,
        min_cov_gap_start=lo,
        max_weight=weight,
        max_weight_witness=lo,
    )


# ---------------------------------------------------------------------------
# Internal Path-Copied Elementary-Segment AVL Node
# ---------------------------------------------------------------------------

class _SegNode:
    """Persistent AVL node representing one elementary segment [lo, hi) plus its
    left/right subtrees and an additive lazy delta (dc, dw) applied to the whole subtree.
    `lref` is the number of active intervals whose start or end equals `lo`.
    """

    __slots__ = (
        "lo", "hi", "cov", "weight", "lref",
        "left", "right", "height", "size",
        "dc", "dw", "summary",
    )

    def __init__(
        self,
        lo: float,
        hi: float,
        cov: int,
        weight: float,
        lref: int,
        left: Optional[_SegNode],
        right: Optional[_SegNode],
        height: int,
        size: int,
        dc: int,
        dw: float,
        summary: GapSummary,
    ) -> None:
        self.lo = lo
        self.hi = hi
        self.cov = cov
        self.weight = weight
        self.lref = lref
        self.left = left
        self.right = right
        self.height = height
        self.size = size
        self.dc = dc
        self.dw = dw
        self.summary = summary


def _h(n: Optional[_SegNode]) -> int:
    return 0 if n is None else n.height


def _sz(n: Optional[_SegNode]) -> int:
    return 0 if n is None else n.size


def _make(
    lo: float,
    hi: float,
    cov: int,
    weight: float,
    lref: int,
    left: Optional[_SegNode],
    right: Optional[_SegNode],
) -> _SegNode:
    s = _leaf_summary(lo, hi, cov, weight)
    if left is not None:
        s = _combine_summary(left.summary, s)
    if right is not None:
        s = _combine_summary(s, right.summary)
    hl = _h(left)
    hr = _h(right)
    return _SegNode(
        lo, hi, cov, weight, lref,
        left, right,
        (hl if hl > hr else hr) + 1,
        1 + _sz(left) + _sz(right),
        0, 0.0, s,
    )


def _apply_delta(node: Optional[_SegNode], dc: int, dw: float) -> Optional[_SegNode]:
    if node is None or (dc == 0 and dw == 0.0):
        return node
    return _SegNode(
        node.lo, node.hi, node.cov, node.weight, node.lref,
        node.left, node.right, node.height, node.size,
        node.dc + dc, node.dw + dw,
        _shift_summary(node.summary, dc, dw),
    )


def _push(node: _SegNode) -> Tuple[float, float, int, float, int, Optional[_SegNode], Optional[_SegNode]]:
    if node.dc == 0 and node.dw == 0.0:
        return node.lo, node.hi, node.cov, node.weight, node.lref, node.left, node.right
    return (
        node.lo,
        node.hi,
        node.cov + node.dc,
        node.weight + node.dw,
        node.lref,
        _apply_delta(node.left, node.dc, node.dw),
        _apply_delta(node.right, node.dc, node.dw),
    )


def _balance(
    lo: float, hi: float, cov: int, weight: float, lref: int,
    left: Optional[_SegNode], right: Optional[_SegNode],
) -> _SegNode:
    hl = _h(left)
    hr = _h(right)
    if hl > hr + 1:
        assert left is not None
        llo, lhi, lcov, lw, llref, ll, lr = _push(left)
        if _h(ll) >= _h(lr):
            return _make(llo, lhi, lcov, lw, llref, ll, _make(lo, hi, cov, weight, lref, lr, right))
        assert lr is not None
        lrlo, lrhi, lrcov, lrw, lrlref, lrl, lrr = _push(lr)
        return _make(
            lrlo, lrhi, lrcov, lrw, lrlref,
            _make(llo, lhi, lcov, lw, llref, ll, lrl),
            _make(lo, hi, cov, weight, lref, lrr, right),
        )
    if hr > hl + 1:
        assert right is not None
        rlo, rhi, rcov, rw, rlref, rl, rr = _push(right)
        if _h(rr) >= _h(rl):
            return _make(rlo, rhi, rcov, rw, rlref, _make(lo, hi, cov, weight, lref, left, rl), rr)
        assert rl is not None
        rllo, rlhi, rlcov, rlw, rllref, rll, rlr = _push(rl)
        return _make(
            rllo, rlhi, rlcov, rlw, rllref,
            _make(lo, hi, cov, weight, lref, left, rll),
            _make(rlo, rhi, rcov, rw, rlref, rlr, rr),
        )
    return _make(lo, hi, cov, weight, lref, left, right)


def _join_pivot(
    left: Optional[_SegNode],
    lo: float, hi: float, cov: int, weight: float, lref: int,
    right: Optional[_SegNode],
) -> _SegNode:
    hl = _h(left)
    hr = _h(right)
    if hl > hr + 1:
        assert left is not None
        llo, lhi, lcov, lw, llref, ll, lr = _push(left)
        return _balance(llo, lhi, lcov, lw, llref, ll, _join_pivot(lr, lo, hi, cov, weight, lref, right))
    if hr > hl + 1:
        assert right is not None
        rlo, rhi, rcov, rw, rlref, rl, rr = _push(right)
        return _balance(rlo, rhi, rcov, rw, rlref, _join_pivot(left, lo, hi, cov, weight, lref, rl), rr)
    return _make(lo, hi, cov, weight, lref, left, right)


def _pop_min(node: _SegNode) -> Tuple[Tuple[float, float, int, float, int], Optional[_SegNode]]:
    lo, hi, cov, weight, lref, l, r = _push(node)
    if l is None:
        return (lo, hi, cov, weight, lref), r
    item, nl = _pop_min(l)
    return item, _balance(lo, hi, cov, weight, lref, nl, r)


def _pop_max(node: _SegNode) -> Tuple[Optional[_SegNode], Tuple[float, float, int, float, int]]:
    lo, hi, cov, weight, lref, l, r = _push(node)
    if r is None:
        return l, (lo, hi, cov, weight, lref)
    nr, item = _pop_max(r)
    return _balance(lo, hi, cov, weight, lref, l, nr), item


def _concat(left: Optional[_SegNode], right: Optional[_SegNode]) -> Optional[_SegNode]:
    if left is None:
        return right
    if right is None:
        return left
    if left.height >= right.height:
        nl, (lo, hi, cov, w, lref) = _pop_max(left)
        return _join_pivot(nl, lo, hi, cov, w, lref, right)
    (lo, hi, cov, w, lref), nr = _pop_min(right)
    return _join_pivot(left, lo, hi, cov, w, lref, nr)


def _split_by_coord(node: Optional[_SegNode], x: float) -> Tuple[Optional[_SegNode], Optional[_SegNode]]:
    """Split elementary-segment tree at coordinate x into:
      - left:  all segments with hi <= x
      - right: all segments with lo >= x
    If x falls strictly inside an elementary segment [lo, hi) (lo < x < hi),
    that segment is split into [lo, x) (in left) and [x, hi) (in right, lref=0).
    """
    if node is None:
        return None, None
    if x <= node.summary.lo:
        return None, node
    if x >= node.summary.hi:
        return node, None
    lo, hi, cov, weight, lref, l, r = _push(node)
    if x <= lo:
        ll, lr = _split_by_coord(l, x)
        return ll, _join_pivot(lr, lo, hi, cov, weight, lref, r)
    if x >= hi:
        rl, rr = _split_by_coord(r, x)
        return _join_pivot(l, lo, hi, cov, weight, lref, rl), rr
    # Strictly inside [lo, hi): split this elementary segment at x!
    left_tree = _join_pivot(l, lo, x, cov, weight, lref, None)
    right_tree = _join_pivot(None, x, hi, cov, weight, 0, r)
    return left_tree, right_tree


def _add_lref_first(node: _SegNode, delta: int) -> _SegNode:
    """Increment/decrement `lref` on the leftmost segment of a non-empty tree."""
    lo, hi, cov, weight, lref, l, r = _push(node)
    if l is None:
        return _make(lo, hi, cov, weight, lref + delta, None, r)
    return _make(lo, hi, cov, weight, lref, _add_lref_first(l, delta), r)


def _coalesce_boundary(left: Optional[_SegNode], right: Optional[_SegNode]) -> Optional[_SegNode]:
    """Concatenate `left` and `right`; if the boundary endpoint (right's leftmost `lo`)
    has `lref == 0`, coalesce the two adjacent elementary segments into one!
    """
    if left is None:
        return right
    if right is None:
        return left
    (rlo, rhi, rcov, rw, rlref), r_rest = _pop_min(right)
    if rlref > 0:
        return _join_pivot(left, rlo, rhi, rcov, rw, rlref, r_rest)
    # rlref == 0: coalesce left's rightmost segment [llo, rlo) with [rlo, rhi)
    l_rest, (llo, lhi, lcov, lw, llref) = _pop_max(left)
    return _join_pivot(l_rest, llo, rhi, lcov, lw, llref, r_rest)


# ---------------------------------------------------------------------------
# Read-Only Zero-Allocation Queries
# ---------------------------------------------------------------------------

def _stab(node: Optional[_SegNode], x: float, acc_dc: int, acc_dw: float) -> Tuple[int, float]:
    while node is not None:
        if x < node.summary.lo or x >= node.summary.hi:
            return 0, 0.0
        dc = acc_dc + node.dc
        dw = acc_dw + node.dw
        if x < node.lo:
            node = node.left
            acc_dc, acc_dw = dc, dw
        elif x >= node.hi:
            node = node.right
            acc_dc, acc_dw = dc, dw
        else:
            return node.cov + dc, node.weight + dw
    return 0, 0.0


def _query_range_summary(
    node: Optional[_SegNode],
    a: float,
    b: float,
    acc_dc: int,
    acc_dw: float,
) -> Optional[GapSummary]:
    """Zero-allocation GapSummary over the intersection of [a, b) with node's span."""
    if node is None or a >= b or b <= node.summary.lo or a >= node.summary.hi:
        return None
    if a <= node.summary.lo and b >= node.summary.hi:
        return _shift_summary(node.summary, acc_dc, acc_dw)
    dc = acc_dc + node.dc
    dw = acc_dw + node.dw
    res: Optional[GapSummary] = None
    if node.left is not None and a < node.lo:
        res = _query_range_summary(node.left, a, b, dc, dw)
    if a < node.hi and b > node.lo:
        sub_lo = a if a > node.lo else node.lo
        sub_hi = b if b < node.hi else node.hi
        mid_s = _leaf_summary(sub_lo, sub_hi, node.cov + dc, node.weight + dw)
        res = mid_s if res is None else _combine_summary(res, mid_s)
    if node.right is not None and b > node.hi:
        rs = _query_range_summary(node.right, a, b, dc, dw)
        if rs is not None:
            res = rs if res is None else _combine_summary(res, rs)
    return res


def _earliest_slot_in_node(
    node: _SegNode,
    target_cov: int,
    min_len: float,
    acc_dc: int,
) -> Optional[Tuple[float, float]]:
    """Find the earliest contiguous subinterval of length >= min_len inside `node`
    achieving exact coverage count `target_cov` in O(log n) worst-case.
    """
    eff_min = node.summary.min_cov + acc_dc
    if eff_min > target_cov or node.summary.min_cov_max_gap < min_len:
        return None
    dc = acc_dc + node.dc

    # 1. Check left subtree first (earliest!)
    l = node.left
    if l is not None and (l.summary.min_cov + dc == target_cov) and l.summary.min_cov_max_gap >= min_len:
        return _earliest_slot_in_node(l, target_cov, min_len, dc)

    # 2. Check boundary crossing from left's suffix into this segment (and into right's prefix!)
    cur_cov = node.cov + dc
    if cur_cov == target_cov:
        l_suff = (
            l.summary.min_cov_suffix_gap
            if (l is not None and l.summary.min_cov + dc == target_cov)
            else 0.0
        )
        r = node.right
        r_pref = (
            r.summary.min_cov_prefix_gap
            if (r is not None and r.summary.min_cov + dc == target_cov)
            else 0.0
        )
        span_len = l_suff + (node.hi - node.lo) + r_pref
        if span_len >= min_len:
            start = node.lo - l_suff
            return (start, start + min_len)

    # 3. Check right subtree
    r = node.right
    if r is not None and (r.summary.min_cov + dc == target_cov) and r.summary.min_cov_max_gap >= min_len:
        return _earliest_slot_in_node(r, target_cov, min_len, dc)

    return None


# ---------------------------------------------------------------------------
# Public Immutable Persistent API
# ---------------------------------------------------------------------------

class PersistentKleeGapIntervalTree:
    """Fully persistent dynamic interval-aggregation and gap-search tree."""

    __slots__ = ("_root", "_rref", "_count")

    def __init__(self, root: Optional[_SegNode] = None, rref: int = 0, count: int = 0) -> None:
        self._root = root
        self._rref = rref  # number of active intervals ending at root.summary.hi
        self._count = count

    @classmethod
    def empty(cls) -> PersistentKleeGapIntervalTree:
        return cls(None, 0, 0)

    def __len__(self) -> int:
        """Number of active intervals."""
        return self._count

    def segment_count(self) -> int:
        """Number of elementary segments stored (strictly <= max(0, 2*n - 1))."""
        return _sz(self._root)

    def insert(self, lo: float, hi: float, weight: float = 1.0) -> PersistentKleeGapIntervalTree:
        """Insert half-open interval [lo, hi) with weight > 0 in O(log n) worst-case."""
        if hi <= lo:
            raise ValueError(f"Interval must have lo < hi, got [{lo}, {hi})")
        if weight < 0.0:
            raise ValueError(f"Weight must be non-negative, got {weight}")

        if self._root is None:
            node = _make(lo, hi, 1, weight, 1, None, None)
            return PersistentKleeGapIntervalTree(node, 1, 1)

        root = self._root
        rref = self._rref
        span_lo = root.summary.lo
        span_hi = root.summary.hi

        # Extend left if lo < span_lo
        if lo < span_lo:
            if hi <= span_lo:
                gap_node = _make(hi, span_lo, 0, 0.0, 1, None, None) if hi < span_lo else None
                new_node = _make(lo, hi, 1, weight, 1, None, None)
                if gap_node is not None:
                    merged = _concat(_concat(new_node, gap_node), root)
                else:
                    # hi == span_lo: increment span_lo's lref by 1
                    merged = _concat(new_node, _add_lref_first(root, 1))
                return PersistentKleeGapIntervalTree(merged, rref, self._count + 1)
            # lo < span_lo < hi: prepend zero-coverage bridge [lo, span_lo) with lref=0
            bridge = _make(lo, span_lo, 0, 0.0, 0, None, None)
            root = _concat(bridge, root)
            span_lo = lo

        # Extend right if hi > span_hi
        if hi > span_hi:
            if lo >= span_hi:
                gap_node = _make(span_hi, lo, 0, 0.0, rref, None, None) if lo > span_hi else None
                new_node = _make(lo, hi, 1, weight, (rref + 1) if lo == span_hi else 1, None, None)
                merged = _concat(_concat(root, gap_node), new_node) if gap_node is not None else _concat(root, new_node)
                return PersistentKleeGapIntervalTree(merged, 1, self._count + 1)
            # lo < span_hi < hi: append zero-coverage bridge [span_hi, hi) with lref=rref
            bridge = _make(span_hi, hi, 0, 0.0, rref, None, None)
            root = _concat(root, bridge)
            rref = 0
            span_hi = hi

        # Now span_lo <= lo < hi <= span_hi
        left, rest = _split_by_coord(root, lo)
        mid, right = _split_by_coord(rest, hi)
        assert mid is not None
        mid = _apply_delta(mid, 1, weight)
        mid = _add_lref_first(mid, 1)
        if right is not None:
            right = _add_lref_first(right, 1)
        else:
            rref += 1

        new_root = _concat(_concat(left, mid), right)
        return PersistentKleeGapIntervalTree(new_root, rref, self._count + 1)

    def delete(self, lo: float, hi: float, weight: float = 1.0) -> PersistentKleeGapIntervalTree:
        """Delete one occurrence of [lo, hi) with weight in O(log n) worst-case,
        automatically coalescing any dead endpoints so tree size stays <= 2n - 1.
        """
        if self._root is None or hi <= lo:
            raise ValueError("Cannot delete from empty tree or invalid interval")
        if lo < self._root.summary.lo or hi > self._root.summary.hi:
            raise ValueError(f"Interval [{lo}, {hi}) not contained in active span")

        left, rest = _split_by_coord(self._root, lo)
        mid, right = _split_by_coord(rest, hi)
        assert mid is not None
        mid = _apply_delta(mid, -1, -weight)
        mid = _add_lref_first(mid, -1)

        rref = self._rref
        if right is not None:
            right = _add_lref_first(right, -1)
            mid_right = _coalesce_boundary(mid, right)
        else:
            rref -= 1
            mid_right = mid

        # Coalesce at lo
        if left is not None:
            new_root = _coalesce_boundary(left, mid_right)
        else:
            new_root = mid_right

        # Trim leading dead segment if leftmost endpoint's lref dropped to 0
        if new_root is not None:
            (flo, fhi, fcov, fw, flref), f_rest = _pop_min(new_root)
            if flref == 0:
                new_root = f_rest
            else:
                new_root = _join_pivot(None, flo, fhi, fcov, fw, flref, f_rest)

        # Trim trailing dead segment if rightmost rref dropped to 0
        if new_root is not None and rref == 0:
            l_rest, (llo, lhi, lcov, lw, llref) = _pop_max(new_root)
            new_root = l_rest
            rref = llref if new_root is not None else 0

        if new_root is None:
            return PersistentKleeGapIntervalTree(None, 0, 0)
        return PersistentKleeGapIntervalTree(new_root, rref, self._count - 1)

    # ------------------------------------------------------------------
    # O(1) Global Queries
    # ------------------------------------------------------------------

    def klee_measure(self) -> float:
        """O(1) worst-case total length of the union of all active intervals."""
        return 0.0 if self._root is None else self._root.summary.covered_len

    def peak_overlap(self) -> Tuple[float, Optional[float]]:
        """O(1) worst-case (max_overlapping_weight, witnessing_coordinate)."""
        if self._root is None:
            return 0.0, None
        s = self._root.summary
        return s.max_weight, s.max_weight_witness

    def longest_internal_free_gap(self) -> Tuple[float, Optional[float]]:
        """O(1) worst-case (length, start) of the longest uncovered gap strictly
        within the active span [span_lo, span_hi).
        """
        if self._root is None:
            return 0.0, None
        s = self._root.summary
        if s.min_cov > 0:
            return 0.0, None
        return s.min_cov_max_gap, s.min_cov_gap_start

    # ------------------------------------------------------------------
    # O(log n) Point and Windowed Range Queries
    # ------------------------------------------------------------------

    def stab(self, x: float) -> Tuple[int, float]:
        """O(log n) worst-case (count, total_weight) of intervals covering point x."""
        return _stab(self._root, x, 0, 0.0)

    def _window_summary(self, a: float, b: float) -> GapSummary:
        """Exact GapSummary over [a, b), including uncovered margins outside the active span."""
        if self._root is None:
            return _leaf_summary(a, b, 0, 0.0)
        span_lo = self._root.summary.lo
        span_hi = self._root.summary.hi
        if b <= span_lo or a >= span_hi:
            return _leaf_summary(a, b, 0, 0.0)
        res: Optional[GapSummary] = None
        if a < span_lo:
            res = _leaf_summary(a, span_lo, 0, 0.0)
        inner = _query_range_summary(self._root, a, b, 0, 0.0)
        if inner is not None:
            res = inner if res is None else _combine_summary(res, inner)
        if b > span_hi:
            tail = _leaf_summary(span_hi, b, 0, 0.0)
            res = tail if res is None else _combine_summary(res, tail)
        assert res is not None
        return res

    def klee_measure_range(self, a: float, b: float) -> float:
        """O(log n) worst-case length of union of intervals intersected with [a, b)."""
        if b <= a:
            return 0.0
        return self._window_summary(a, b).covered_len

    def peak_overlap_range(self, a: float, b: float) -> Tuple[float, float]:
        """O(log n) worst-case (max_weight, witness) over window [a, b)."""
        if b <= a:
            raise ValueError("Empty query window")
        s = self._window_summary(a, b)
        return s.max_weight, s.max_weight_witness

    def longest_free_gap_range(self, a: float, b: float) -> Tuple[float, Optional[float]]:
        """O(log n) worst-case (max_free_len, start) of longest uncovered gap in [a, b)."""
        if b <= a:
            return 0.0, None
        s = self._window_summary(a, b)
        if s.min_cov > 0:
            return 0.0, None
        return s.min_cov_max_gap, s.min_cov_gap_start

    def earliest_min_conflict_slot(
        self,
        a: float,
        b: float,
        min_len: float,
    ) -> Tuple[int, Optional[Tuple[float, float]]]:
        """O(log n) worst-case: find the earliest contiguous slot of length `min_len`
        inside [a, b) achieving the minimum possible coverage count `c*` in [a, b).
        Returns (c*, (start, start + min_len)) if a contiguous run of coverage c*
        with length >= min_len exists, else (c*, None).
        """
        if b - a < min_len or min_len <= 0.0:
            return 0, None
        ws = self._window_summary(a, b)
        target_cov = ws.min_cov
        if ws.min_cov_max_gap < min_len:
            return target_cov, None

        if self._root is None:
            return 0, (a, a + min_len)

        span_lo = self._root.summary.lo
        span_hi = self._root.summary.hi

        # Case 1: Leading uncovered margin [a, span_lo)
        if target_cov == 0 and a < span_lo:
            if span_lo >= b:
                return 0, (a, a + min_len)
            lead_len = span_lo - a
            if lead_len >= min_len:
                return 0, (a, a + min_len)
            # Check if [a, span_lo) merges with tree's prefix gap!
            inner_s = _query_range_summary(self._root, span_lo, b, 0, 0.0)
            if inner_s is not None and inner_s.min_cov == 0:
                if lead_len + inner_s.min_cov_prefix_gap >= min_len:
                    return 0, (a, a + min_len)

        # Case 2: Extract temporary persistent slice of [max(a, span_lo), min(b, span_hi))
        # in O(log n) and run O(log n) binary descent for the earliest slot!
        in_lo = a if a > span_lo else span_lo
        in_hi = b if b < span_hi else span_hi
        if in_lo < in_hi:
            _, rest = _split_by_coord(self._root, in_lo)
            mid, _ = _split_by_coord(rest, in_hi)
            if mid is not None:
                found = _earliest_slot_in_node(mid, target_cov, min_len, 0)
                if found is not None:
                    return target_cov, found
                # Case 3: Check boundary crossing from mid's suffix into trailing margin [span_hi, b)
                if target_cov == 0 and b > span_hi:
                    suff = mid.summary.min_cov_suffix_gap if mid.summary.min_cov == 0 else 0.0
                    if suff + (b - span_hi) >= min_len:
                        start = span_hi - suff
                        return 0, (start, start + min_len)

        # Case 4: Pure trailing uncovered margin [span_hi, b)
        if target_cov == 0 and b > span_hi and (b - max(a, span_hi)) >= min_len:
            start = max(a, span_hi)
            return 0, (start, start + min_len)

        return target_cov, None

    def earliest_free_slot(self, a: float, b: float, min_len: float) -> Optional[Tuple[float, float]]:
        """O(log n) worst-case first-fit free slot of length `min_len` inside [a, b)."""
        cov, slot = self.earliest_min_conflict_slot(a, b, min_len)
        return slot if cov == 0 else None
