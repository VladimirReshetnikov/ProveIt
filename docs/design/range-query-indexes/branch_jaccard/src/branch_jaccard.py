"""BranchJaccard: Online Fully Persistent Range Set-Intersection & Jaccard Index.

Maintains an arbitrarily branching version tree of fixed-length arrays A_v[0..n-1]
under online point assignments `update(v, idx, val) -> v'`, and answers exact,
deterministic cross-version range set-algebra queries between ANY two retained
versions v1, v2 and ANY two subarrays [l1, r1) and [l2, r2):
  - range_distinct(v, l, r):                 |set(A_v[l:r])|
  - range_intersect(v1, l1, r1, v2, l2, r2): |S1 & S2|
  - range_union(v1, l1, r1, v2, l2, r2):     |S1 | S2|
  - range_sym_diff(v1, l1, r1, v2, l2, r2):  |S1 ^ S2|
  - range_jaccard(v1, l1, r1, v2, l2, r2):   |S1 & S2| / |S1 | S2|
  - range_subset(v1, l1, r1, v2, l2, r2):    S1 <= S2

Key algorithmic ingredients:
  1. Version-tree checkpointing: every version lies at distance <= T from an
     ancestor checkpoint c(v), storing a compact delta list of <= T edits.
  2. 4D First-Occurrence Hyperrectangle Difference Array: for any pair of
     checkpoints (c1, c2) partitioned into m = ceil(n / B) blocks, each color x
     occurring in k1 blocks of c1 and k2 blocks of c2 contributes 4 point updates
     per (r, s) pair to a 4D difference array of size (m + 1)^4, followed by
     4 prefix-sum sweeps — computing ALL m^4 exact block-span intersection sizes
     in O(m * n + m^4) deterministic time (zero fast matrix multiplication).
  3. Exact Dirty-Color Correction: at query time, only the <= 4(B + T) colors
     touched by the boundary margins or version deltas can differ between the
     block-aligned checkpoint interiors and the true version ranges; each is
     corrected in O(log n) via sorted position lists.

With m = Theta(n^{1/4}), B = T = Theta(n^{3/4}) over U = O(n) branching updates:
  - Amortized update time: O(n^{3/4})
  - Worst-case query time: O(n^{3/4} log n)  (strictly sublinear vs Theta(n)!)

Zero external dependencies; requires Python 3.10+.
"""

from __future__ import annotations

from array import array
from bisect import bisect_left
from collections import defaultdict
import math
from typing import Dict, Hashable, List, Optional, Sequence, Set, Tuple


class _Checkpoint:
    """Materialized checkpoint snapshot with sorted color-position index and
    per-color distinct block lists.
    """

    __slots__ = ("cid", "arr", "pos", "blocks", "m")

    def __init__(self, cid: int, arr: List[Hashable], block_size: int, num_blocks: int) -> None:
        self.cid = cid
        self.arr = arr
        self.m = num_blocks
        pos: Dict[Hashable, List[int]] = defaultdict(list)
        blocks: Dict[Hashable, List[int]] = defaultdict(list)
        for i, val in enumerate(arr):
            pos[val].append(i)
            b = i // block_size
            bl = blocks[val]
            if not bl or bl[-1] != b:
                bl.append(b)
        self.pos = dict(pos)
        self.blocks = dict(blocks)

    def freq_in_range(self, val: Hashable, l: int, r: int) -> int:
        """Exact multiplicity of `val` in A_c[l:r] in O(log n)."""
        plist = self.pos.get(val)
        if not plist:
            return 0
        return bisect_left(plist, r) - bisect_left(plist, l)


class _Version:
    """Lightweight immutable version node referencing its ancestor checkpoint
    and a compact coalesced delta map of at most T modified indices.
    """

    __slots__ = ("vid", "checkpoint", "depth", "deltas")

    def __init__(
        self,
        vid: int,
        checkpoint: _Checkpoint,
        depth: int,
        deltas: Dict[int, Hashable],
    ) -> None:
        self.vid = vid
        self.checkpoint = checkpoint
        self.depth = depth
        self.deltas = deltas


def _build_4d_intersection_table(c1: _Checkpoint, c2: _Checkpoint, m: int) -> array:
    """Build exact (m+1)^4 flat 4D table F[i1, j1, i2, j2] = |I1 & I2| for all
    0 <= i1 <= j1 <= m and 0 <= i2 <= j2 <= m in O(m * n + m^4) deterministic time.
    """
    S = m + 1
    S2 = S * S
    S3 = S2 * S
    # Allocate (S + 1) along i1, i2 so boundary decrements at a_r + 1 = m never overflow
    # Actually max index written is a_r + 1 <= m = S - 1! Wait: a_r <= m - 1, so
    # a_r + 1 <= m < S! Thus indices are strictly in [0, m] = [0, S - 1]!!
    # Let's double-check: if a_r == m - 1, then a_r + 1 == m == S - 1 -> IN BOUNDS!
    # We only evaluate prefix sum for i1 in [0..m-1], j1 in [0..m], i2 in [0..m-1], j2 in [0..m]!
    D = array("i", [0]) * (S * S * S * S)

    b1_map = c1.blocks
    b2_map = c2.blocks
    # Iterate over the smaller color dictionary
    if len(b1_map) <= len(b2_map):
        for color, a_list in b1_map.items():
            b_list = b2_map.get(color)
            if b_list is None:
                continue
            prev_a = -1
            for a_r in a_list:
                i1_lo = prev_a + 1
                i1_hi = a_r + 1
                j1 = a_r + 1
                base_lo = i1_lo * S3 + j1 * S2
                base_hi = i1_hi * S3 + j1 * S2
                prev_b = -1
                for b_s in b_list:
                    i2_lo = prev_b + 1
                    i2_hi = b_s + 1
                    j2 = b_s + 1
                    D[base_lo + i2_lo * S + j2] += 1
                    D[base_hi + i2_lo * S + j2] -= 1
                    D[base_lo + i2_hi * S + j2] -= 1
                    D[base_hi + i2_hi * S + j2] += 1
                    prev_b = b_s
                prev_a = a_r
    else:
        for color, b_list in b2_map.items():
            a_list = b1_map.get(color)
            if a_list is None:
                continue
            prev_a = -1
            for a_r in a_list:
                i1_lo = prev_a + 1
                i1_hi = a_r + 1
                j1 = a_r + 1
                base_lo = i1_lo * S3 + j1 * S2
                base_hi = i1_hi * S3 + j1 * S2
                prev_b = -1
                for b_s in b_list:
                    i2_lo = prev_b + 1
                    i2_hi = b_s + 1
                    j2 = b_s + 1
                    D[base_lo + i2_lo * S + j2] += 1
                    D[base_hi + i2_lo * S + j2] -= 1
                    D[base_lo + i2_hi * S + j2] -= 1
                    D[base_hi + i2_hi * S + j2] += 1
                    prev_b = b_s
                prev_a = a_r

    # 4 prefix-sum sweeps along i1, j1, i2, j2 -> total O(m^4) operations!
    # Sweep 1: axis i1 (stride S3)
    for idx in range(S3, S * S3):
        D[idx] += D[idx - S3]
    # Sweep 2: axis j1 (stride S2)
    for i1 in range(S):
        off1 = i1 * S3
        for j1 in range(1, S):
            off2 = off1 + j1 * S2
            prev2 = off2 - S2
            for rem in range(S2):
                D[off2 + rem] += D[prev2 + rem]
    # Sweep 3: axis i2 (stride S)
    for i1 in range(S):
        off1 = i1 * S3
        for j1 in range(S):
            off2 = off1 + j1 * S2
            for i2 in range(1, S):
                off3 = off2 + i2 * S
                prev3 = off3 - S
                for j2 in range(S):
                    D[off3 + j2] += D[prev3 + j2]
    # Sweep 4: axis j2 (stride 1)
    for i1 in range(S):
        off1 = i1 * S3
        for j1 in range(S):
            off2 = off1 + j1 * S2
            for i2 in range(S):
                off3 = off2 + i2 * S
                for j2 in range(1, S):
                    D[off3 + j2] += D[off3 + j2 - 1]

    return D


class BranchJaccardIndex:
    """Online fully persistent cross-version range set-intersection & Jaccard index."""

    def __init__(
        self,
        initial: Sequence[Hashable],
        block_size: Optional[int] = None,
        checkpoint_period: Optional[int] = None,
    ) -> None:
        self.n = len(initial)
        if self.n == 0:
            raise ValueError("Initial array must be non-empty")

        # Default theoretically optimal scaling: m = ceil(n^{1/4}), B = ceil(n / m), T = B
        if block_size is None:
            m_target = max(1, int(round(self.n ** 0.25)))
            self.B = max(1, math.ceil(self.n / m_target))
        else:
            self.B = max(1, block_size)
        self.m = math.ceil(self.n / self.B)
        self.S = self.m + 1
        self.T = max(1, checkpoint_period if checkpoint_period is not None else self.B)

        # Checkpoint storage and pair tables: (min_cid, max_cid) -> 4D flat array
        c0 = _Checkpoint(0, list(initial), self.B, self.m)
        self._checkpoints: List[_Checkpoint] = [c0]
        self._tables: Dict[Tuple[int, int], array] = {
            (0, 0): _build_4d_intersection_table(c0, c0, self.m)
        }
        self._versions: List[_Version] = [_Version(0, c0, 0, {})]

    @property
    def num_versions(self) -> int:
        return len(self._versions)

    @property
    def num_checkpoints(self) -> int:
        return len(self._checkpoints)

    def update(self, version_id: int, index: int, value: Hashable) -> int:
        """Fork `version_id` with A[index] = value. Returns new version_id."""
        if index < 0 or index >= self.n:
            raise IndexError(f"index {index} out of range [0, {self.n})")
        parent = self._versions[version_id]
        new_deltas = dict(parent.deltas)
        if value == parent.checkpoint.arr[index]:
            new_deltas.pop(index, None)
        else:
            new_deltas[index] = value

        new_vid = len(self._versions)
        new_depth = parent.depth + 1

        if new_depth >= self.T:
            # Promote to a new checkpoint!
            arr = list(parent.checkpoint.arr)
            for idx, v in new_deltas.items():
                arr[idx] = v
            new_cid = len(self._checkpoints)
            cp = _Checkpoint(new_cid, arr, self.B, self.m)
            # Precompute cross-checkpoint 4D tables against all existing checkpoints + self
            for old_cp in self._checkpoints:
                self._tables[(old_cp.cid, new_cid)] = _build_4d_intersection_table(old_cp, cp, self.m)
            self._tables[(new_cid, new_cid)] = _build_4d_intersection_table(cp, cp, self.m)
            self._checkpoints.append(cp)
            self._versions.append(_Version(new_vid, cp, 0, {}))
        else:
            self._versions.append(_Version(new_vid, parent.checkpoint, new_depth, new_deltas))

        return new_vid

    def get(self, version_id: int, index: int) -> Hashable:
        """O(1) point read of A_v[index]."""
        ver = self._versions[version_id]
        if index in ver.deltas:
            return ver.deltas[index]
        return ver.checkpoint.arr[index]

    def _lookup_table(self, c1: _Checkpoint, i1: int, j1: int, c2: _Checkpoint, i2: int, j2: int) -> int:
        if i1 >= j1 or i2 >= j2:
            return 0
        S = self.S
        S2 = S * S
        S3 = S2 * S
        if c1.cid <= c2.cid:
            tbl = self._tables[(c1.cid, c2.cid)]
            return tbl[i1 * S3 + j1 * S2 + i2 * S + j2]
        tbl = self._tables[(c2.cid, c1.cid)]
        return tbl[i2 * S3 + j2 * S2 + i1 * S + j1]

    def _collect_boundary_and_deltas(
        self,
        ver: _Version,
        l: int,
        r: int,
    ) -> Tuple[int, int, int, int, Set[Hashable], Dict[Hashable, int]]:
        """Decompose [l, r) into block-aligned interior [iB, jB) (with 0 <= i <= j <= m),
        collect dirty colors from boundary margins + version deltas, and compute net
        multiplicity change per dirty color between checkpoint interior [iB, jB) and A_v[l:r).
        """
        B = self.B
        cp_arr = ver.checkpoint.arr
        deltas = ver.deltas

        i = (l + B - 1) // B
        j = r // B
        if i >= j:
            # Range fits within < 2 blocks: empty interior!
            i = j = 0
            in_lo = in_hi = l
            margins = [(l, r)]
        else:
            in_lo = i * B
            in_hi = j * B
            margins = [(l, in_lo), (in_hi, r)]

        dirty: Set[Hashable] = set()
        delta_freq: Dict[Hashable, int] = defaultdict(int)

        # 1. Boundary margins [l, in_lo) and [in_hi, r): add actual A_v values
        for ml, mr in margins:
            for pos in range(ml, mr):
                val = deltas[pos] if pos in deltas else cp_arr[pos]
                dirty.add(val)
                delta_freq[val] += 1

        # 2. Deltas strictly inside [in_lo, in_hi): subtract old checkpoint val, add new val
        if in_lo < in_hi:
            for pos, new_val in deltas.items():
                if in_lo <= pos < in_hi:
                    old_val = cp_arr[pos]
                    dirty.add(old_val)
                    dirty.add(new_val)
                    delta_freq[old_val] -= 1
                    delta_freq[new_val] += 1

        return i, j, in_lo, in_hi, dirty, delta_freq

    def range_intersect(
        self,
        v1: int, l1: int, r1: int,
        v2: int, l2: int, r2: int,
    ) -> int:
        """Exact |set(A_{v1}[l1:r1]) & set(A_{v2}[l2:r2])| in O((B + T) log n) worst-case."""
        if l1 < 0 or r1 > self.n or l1 > r1 or l2 < 0 or r2 > self.n or l2 > r2:
            raise IndexError("Query range out of bounds")
        if l1 == r1 or l2 == r2:
            return 0

        ver1 = self._versions[v1]
        ver2 = self._versions[v2]
        cp1 = ver1.checkpoint
        cp2 = ver2.checkpoint

        i1, j1, in1_lo, in1_hi, dirty1, df1 = self._collect_boundary_and_deltas(ver1, l1, r1)
        i2, j2, in2_lo, in2_hi, dirty2, df2 = self._collect_boundary_and_deltas(ver2, l2, r2)

        # Fast path: if both interiors are empty, just intersect the two small sets directly!
        if i1 >= j1 and i2 >= j2:
            return sum(1 for c in dirty1 if df1[c] > 0 and df2.get(c, 0) > 0)

        # Base intersection of block-aligned checkpoint interiors in O(1)!
        ans = self._lookup_table(cp1, i1, j1, cp2, i2, j2)

        # Exact correction over the <= 4(B + T) dirty colors
        all_dirty = dirty1 | dirty2
        for color in all_dirty:
            base1 = cp1.freq_in_range(color, in1_lo, in1_hi) if in1_lo < in1_hi else 0
            base2 = cp2.freq_in_range(color, in2_lo, in2_hi) if in2_lo < in2_hi else 0
            cur1 = base1 + df1.get(color, 0)
            cur2 = base2 + df2.get(color, 0)
            was_in = 1 if (base1 > 0 and base2 > 0) else 0
            now_in = 1 if (cur1 > 0 and cur2 > 0) else 0
            ans += now_in - was_in

        return ans

    def range_distinct(self, v: int, l: int, r: int) -> int:
        """Exact |set(A_v[l:r])| in O((B + T) log n) worst-case."""
        if l < 0 or r > self.n or l > r:
            raise IndexError("Query range out of bounds")
        if l == r:
            return 0
        ver = self._versions[v]
        cp = ver.checkpoint
        i, j, in_lo, in_hi, dirty, df = self._collect_boundary_and_deltas(ver, l, r)
        if i >= j:
            return sum(1 for c in dirty if df[c] > 0)
        ans = self._lookup_table(cp, i, j, cp, i, j)
        for color in dirty:
            base = cp.freq_in_range(color, in_lo, in_hi)
            cur = base + df[color]
            if base == 0 and cur > 0:
                ans += 1
            elif base > 0 and cur == 0:
                ans -= 1
        return ans

    def range_union(self, v1: int, l1: int, r1: int, v2: int, l2: int, r2: int) -> int:
        """Exact |S1 | S2|."""
        d1 = self.range_distinct(v1, l1, r1)
        d2 = self.range_distinct(v2, l2, r2)
        inter = self.range_intersect(v1, l1, r1, v2, l2, r2)
        return d1 + d2 - inter

    def range_sym_diff(self, v1: int, l1: int, r1: int, v2: int, l2: int, r2: int) -> int:
        """Exact |S1 ^ S2|."""
        d1 = self.range_distinct(v1, l1, r1)
        d2 = self.range_distinct(v2, l2, r2)
        inter = self.range_intersect(v1, l1, r1, v2, l2, r2)
        return d1 + d2 - 2 * inter

    def range_jaccard(self, v1: int, l1: int, r1: int, v2: int, l2: int, r2: int) -> float:
        """Exact Jaccard similarity |S1 & S2| / |S1 | S2| (1.0 if both empty)."""
        d1 = self.range_distinct(v1, l1, r1)
        d2 = self.range_distinct(v2, l2, r2)
        if d1 == 0 and d2 == 0:
            return 1.0
        inter = self.range_intersect(v1, l1, r1, v2, l2, r2)
        return inter / (d1 + d2 - inter)

    def range_subset(self, v1: int, l1: int, r1: int, v2: int, l2: int, r2: int) -> bool:
        """Exact test whether set(A_{v1}[l1:r1]) <= set(A_{v2}[l2:r2])."""
        return self.range_intersect(v1, l1, r1, v2, l2, r2) == self.range_distinct(v1, l1, r1)
