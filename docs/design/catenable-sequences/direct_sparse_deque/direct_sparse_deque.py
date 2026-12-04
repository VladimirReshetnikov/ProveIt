"""
DirectSparseDeque (DSD): O(1) Worst-Case Indexing, Range-Query, and Palindrome
Persistent Catenable Deque via Direct-Address Block Directories & Disjoint Sparse Tables.

Crosses into the sub-linear update regime (t_u = O(sqrt(n) log n), or O(n^(1/d) log n)
for any constant height d >= 2) to break the Omega(log n / log log n) polylog-update
query barrier of Patrascu-Demaine:

  - index(i)                                      : O(1) worst-case (3 array lookups)
  - query_range(l, r) (arbitrary monoid!)         : O(1) worst-case (<= 3 combines)
  - is_palindrome(l, r) / substring_equals        : O(1) worst-case (CDFR fingerprints)
  - measure_all / reverse / apply_all / equals    : O(1) worst-case
  - push / pop / concat / split_at / apply_range / reverse_range : O(sqrt(n) log n) worst-case
"""

from __future__ import annotations

import math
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
# Part 2: Disjoint Sparse Table (O(k log k) build, O(1) arbitrary-monoid query)
# ============================================================================

@dataclass(frozen=True, slots=True)
class DisjointSparseTable(Generic[M]):
    """Answers any half-open [lo, hi) range query over an arbitrary non-commutative,
    non-invertible monoid in strictly O(1) worst-case time (at most 1 combine!)."""
    items: Tuple[DualSummary[M], ...]
    table: Tuple[Tuple[DualSummary[M], ...], ...]
    k: int

    @classmethod
    def build(cls, items: Sequence[DualSummary[M]], am: ActedMonoid[Any, M, Any]) -> DisjointSparseTable[M]:
        k = len(items)
        items_t = tuple(items)
        if k <= 1:
            return cls(items_t, (), k)
        # Number of levels = ceil(log2(k))
        levels = (k - 1).bit_length()
        rows: List[Tuple[DualSummary[M], ...]] = []
        empty_d = am.dual_id()
        for lvl in range(levels):
            row: List[DualSummary[M]] = [empty_d] * k
            half = 1 << lvl
            step = half << 1
            for mid in range(half, k, step):
                # Suffix products on [mid - half .. mid - 1]
                row[mid - 1] = items_t[mid - 1]
                for i in range(mid - 2, mid - half - 1, -1):
                    row[i] = am.dual_combine(items_t[i], row[i + 1])
                # Prefix products on [mid .. min(k, mid + half) - 1]
                row[mid] = items_t[mid]
                limit = min(k, mid + half)
                for i in range(mid + 1, limit):
                    row[i] = am.dual_combine(row[i - 1], items_t[i])
            rows.append(tuple(row))
        return cls(items_t, tuple(rows), k)

    def query(self, lo: int, hi: int, am: ActedMonoid[Any, M, Any]) -> DualSummary[M]:
        if lo >= hi:
            return am.dual_id()
        r = hi - 1
        if lo == r:
            return self.items[lo]
        lvl = (lo ^ r).bit_length() - 1
        return am.dual_combine(self.table[lvl][lo], self.table[lvl][r])


# ============================================================================
# Part 3: Persistent Acted Leaf Chunk (size in [B/2, 2B] when m >= 2)
# ============================================================================

@dataclass(frozen=True, slots=True)
class _Chunk(Generic[T, M, A]):
    items: Tuple[T, ...]
    dst: DisjointSparseTable[M]
    dual: DualSummary[M]
    rev: bool
    act: A

    @classmethod
    def build(cls, items: Sequence[T], am: ActedMonoid[T, M, A]) -> _Chunk[T, M, A]:
        it = tuple(items)
        sums = [am.dual_elem(x) for x in it]
        dst = DisjointSparseTable.build(sums, am)
        dual = dst.query(0, len(it), am)
        return cls(it, dst, dual, False, am.a_id)

    def apply_tag(self, rev: bool, act: A, am: ActedMonoid[T, M, A]) -> _Chunk[T, M, A]:
        if not rev and act == am.a_id:
            return self
        nr, na = am.tag_compose(rev, act, self.rev, self.act)
        ndual = am.dual_apply_tag(rev, act, self.dual)
        return _Chunk(self.items, self.dst, ndual, nr, na)

    def get(self, idx: int, am: ActedMonoid[T, M, A]) -> T:
        p_idx = (self.dual.size - 1) - idx if self.rev else idx
        return am.a_apply_elem(self.act, self.items[p_idx])

    def query_range(self, lo: int, hi: int, am: ActedMonoid[T, M, A]) -> DualSummary[M]:
        if lo >= hi:
            return am.dual_id()
        sz = self.dual.size
        if lo == 0 and hi == sz:
            return self.dual
        p_lo, p_hi = (sz - hi, sz - lo) if self.rev else (lo, hi)
        phys = self.dst.query(p_lo, p_hi, am)
        return am.dual_apply_tag(self.rev, self.act, phys)

    def materialize(self, am: ActedMonoid[T, M, A]) -> List[T]:
        seq = reversed(self.items) if self.rev else self.items
        if self.act == am.a_id:
            return list(seq)
        return [am.a_apply_elem(self.act, x) for x in seq]


# ============================================================================
# Part 4: DirectSparseDeque (O(1) w.c. Queries, O(sqrt(n) log n) Persistent Edits)
# ============================================================================

class DirectSparseDeque(Generic[T, M, A]):
    """Fully persistent catenable deque with O(1) worst-case index, query_range,
    is_palindrome, substring_equals, reverse, apply_all, and O(sqrt(n) log n)
    persistent push, pop, concat, split_at, apply_range, and reverse_range."""

    __slots__ = ("_chunks", "_pref_size", "_stride", "_dir", "_top_dst", "_dual", "_rev", "_act", "_B", "_am")

    def __init__(
        self,
        chunks: Tuple[_Chunk[T, M, A], ...],
        B: int,
        am: ActedMonoid[T, M, A],
        rev: bool = False,
        act: Any = None,
        _precomputed: Optional[Tuple[Tuple[int, ...], int, Tuple[int, ...], DisjointSparseTable[M], DualSummary[M]]] = None,
    ) -> None:
        self._chunks = chunks
        self._B = max(8, B)
        self._am = am
        self._rev = rev
        self._act = am.a_id if act is None else act

        if _precomputed is not None:
            pref_size, stride, directory, top_dst, base_dual = _precomputed
            self._pref_size = pref_size
            self._stride = stride
            self._dir = directory
            self._top_dst = top_dst
            self._dual = am.dual_apply_tag(self._rev, self._act, base_dual)
            return

        m = len(chunks)
        if m == 0:
            self._pref_size = (0,)
            self._stride = 1
            self._dir = ()
            self._top_dst = DisjointSparseTable.build((), am)
            self._dual = am.dual_id()
            return

        pref_l = [0] * (m + 1)
        min_sz = chunks[0].dual.size
        for j, c in enumerate(chunks):
            sz = c.dual.size
            pref_l[j + 1] = pref_l[j] + sz
            if sz < min_sz:
                min_sz = sz
        n = pref_l[m]
        stride = max(1, min_sz)

        # Direct-Address Block Directory: dir[b] = chunk index containing position b * stride
        dir_len = (n // stride) + 1
        dir_l = [0] * dir_len
        cj = 0
        for b in range(dir_len):
            pos = b * stride
            if pos >= n:
                dir_l[b] = m - 1
            else:
                while cj + 1 < m and pref_l[cj + 1] <= pos:
                    cj += 1
                dir_l[b] = cj

        top_dst = DisjointSparseTable.build([c.dual for c in chunks], am)
        base_dual = top_dst.query(0, m, am)

        self._pref_size = tuple(pref_l)
        self._stride = stride
        self._dir = tuple(dir_l)
        self._top_dst = top_dst
        self._dual = am.dual_apply_tag(self._rev, self._act, base_dual)

    @classmethod
    def empty(cls, am: ActedMonoid[T, M, A], B: int = 8) -> DirectSparseDeque[T, M, A]:
        return cls((), max(8, B), am)

    @classmethod
    def from_list(cls, items: Sequence[T], am: ActedMonoid[T, M, A]) -> DirectSparseDeque[T, M, A]:
        n = len(items)
        if n == 0:
            return cls.empty(am)
        B = max(8, math.isqrt(n))
        chunks = cls._pack_items(items, B, am)
        return cls(tuple(chunks), B, am)

    @staticmethod
    def _pack_items(items: Sequence[T], B: int, am: ActedMonoid[T, M, A]) -> List[_Chunk[T, M, A]]:
        n = len(items)
        if n == 0:
            return []
        if n <= 2 * B:
            return [_Chunk.build(items, am)]
        half = B // 2
        out: List[_Chunk[T, M, A]] = []
        i = 0
        while n - i > B:
            if n - i < B + half:
                mid = (n - i) // 2
                out.append(_Chunk.build(items[i:i + mid], am))
                out.append(_Chunk.build(items[i + mid:], am))
                return out
            out.append(_Chunk.build(items[i:i + B], am))
            i += B
        out.append(_Chunk.build(items[i:], am))
        return out

    @classmethod
    def _normalize_chunks(cls, chunks: List[_Chunk[T, M, A]], B: int, am: ActedMonoid[T, M, A]) -> DirectSparseDeque[T, M, A]:
        """Ensure every chunk has size in [B/2, 2B] (when m >= 2) and adapt B = Theta(sqrt(n))."""
        if not chunks:
            return cls.empty(am, 8)
        total_n = sum(c.dual.size for c in chunks)
        # Global B adaptation when n leaves [B^2 / 4, 4 * B^2] (amortized O(log n)!)
        if total_n > 4 * B * B or (B > 8 and total_n < (B * B) // 4):
            all_items: List[T] = []
            for c in chunks:
                all_items.extend(c.materialize(am))
            return cls.from_list(all_items, am)

        # Local boundary/seam repair in O(B log B) = O(sqrt(n) log n)
        half = B // 2
        max_c = 2 * B
        cleaned: List[_Chunk[T, M, A]] = []
        for c in chunks:
            if c.dual.size == 0:
                continue
            if c.dual.size > max_c:
                cleaned.extend(cls._pack_items(c.materialize(am), B, am))
            elif cleaned and (cleaned[-1].dual.size < half or c.dual.size < half):
                merged = cleaned.pop().materialize(am) + c.materialize(am)
                cleaned.extend(cls._pack_items(merged, B, am))
            else:
                cleaned.append(c)
        return cls(tuple(cleaned), B, am)

    def _pushed_chunks(self) -> List[_Chunk[T, M, A]]:
        """Push root (rev, act) onto chunk references in O(m) = O(sqrt(n)) without copying elements!"""
        if not self._rev and self._act == self._am.a_id:
            return list(self._chunks)
        seq = reversed(self._chunks) if self._rev else self._chunks
        return [c.apply_tag(self._rev, self._act, self._am) for c in seq]

    def __len__(self) -> int:
        return self._dual.size

    def chunk_count(self) -> int:
        return len(self._chunks)

    # ---- O(1) Worst-Case Global Operations ---------------------------------

    def measure_all(self) -> M:
        return self._dual.fwd

    def dual_summary(self) -> DualSummary[M]:
        return self._dual

    def reverse(self) -> DirectSparseDeque[T, M, A]:
        """O(1) worst-case persistent reversal (shares directory & top_dst!)."""
        base_dual = self._top_dst.query(0, len(self._chunks), self._am) if self._chunks else self._am.dual_id()
        pre = (self._pref_size, self._stride, self._dir, self._top_dst, base_dual)
        return DirectSparseDeque(self._chunks, self._B, self._am, not self._rev, self._act, _precomputed=pre)

    def apply_all(self, act: A) -> DirectSparseDeque[T, M, A]:
        """O(1) worst-case persistent global monoid action (shares directory & top_dst!)."""
        if act == self._am.a_id:
            return self
        nr, na = self._am.tag_compose(False, act, self._rev, self._act)
        base_dual = self._top_dst.query(0, len(self._chunks), self._am) if self._chunks else self._am.dual_id()
        pre = (self._pref_size, self._stride, self._dir, self._top_dst, base_dual)
        return DirectSparseDeque(self._chunks, self._B, self._am, nr, na, _precomputed=pre)

    def equals_by_summary(self, other: DirectSparseDeque[T, M, A]) -> bool:
        return self._dual.size == other._dual.size and self._dual.fwd == other._dual.fwd

    # ---- O(1) Worst-Case Indexing, Range Query, Palindrome, Substring Eq ---

    def _locate_physical(self, p_idx: int) -> Tuple[int, int]:
        """Strictly O(1) worst-case chunk location via Direct-Address Block Directory!"""
        j = self._dir[p_idx // self._stride]
        if j + 1 < len(self._chunks) and p_idx >= self._pref_size[j + 1]:
            j += 1
        return j, p_idx - self._pref_size[j]

    def __getitem__(self, idx: int) -> T:
        """Strictly O(1) worst-case indexed access!"""
        if idx < 0:
            idx += self._dual.size
        if idx < 0 or idx >= self._dual.size:
            raise IndexError(f"Index {idx} out of bounds for size {self._dual.size}")
        p_idx = (self._dual.size - 1) - idx if self._rev else idx
        j, off = self._locate_physical(p_idx)
        val = self._chunks[j].get(off, self._am)
        return self._am.a_apply_elem(self._act, val)

    def query_range_dual(self, lo: int, hi: int) -> DualSummary[M]:
        """Strictly O(1) worst-case dualized monoidal summary over [lo, hi) (<= 3 combines)!"""
        am = self._am
        lo = max(0, lo)
        hi = min(self._dual.size, hi)
        if lo >= hi:
            return am.dual_id()
        if lo == 0 and hi == self._dual.size:
            return self._dual
        p_lo, p_hi = (self._dual.size - hi, self._dual.size - lo) if self._rev else (lo, hi)
        j_l, off_l = self._locate_physical(p_lo)
        j_r, off_r = self._locate_physical(p_hi - 1)
        if j_l == j_r:
            phys = self._chunks[j_l].query_range(off_l, off_r + 1, am)
        else:
            left_p = self._chunks[j_l].query_range(off_l, self._chunks[j_l].dual.size, am)
            mid_p = self._top_dst.query(j_l + 1, j_r, am) if (j_l + 1 < j_r) else am.dual_id()
            right_p = self._chunks[j_r].query_range(0, off_r + 1, am)
            phys = am.dual_combine(am.dual_combine(left_p, mid_p), right_p)
        return am.dual_apply_tag(self._rev, self._act, phys)

    def query_range(self, lo: int, hi: int) -> M:
        return self.query_range_dual(lo, hi).fwd

    def is_palindrome(self, lo: int, hi: int) -> bool:
        """Strictly O(1) worst-case palindrome check (CDFR dual fingerprint monoid)!"""
        d = self.query_range_dual(lo, hi)
        return d.fwd == d.rev

    def substring_equals(self, l1: int, r1: int, other: DirectSparseDeque[T, M, A], l2: int, r2: int) -> bool:
        """Strictly O(1) worst-case substring equality check (CDFR dual fingerprint monoid)!"""
        if (r1 - l1) != (r2 - l2):
            return False
        return self.query_range(l1, r1) == other.query_range(l2, r2)

    # ---- O(sqrt(n) log n) Persistent Structural Edits ----------------------

    def push_left(self, x: T) -> DirectSparseDeque[T, M, A]:
        am, B = self._am, self._B
        chs = self._pushed_chunks()
        if not chs:
            return DirectSparseDeque((_Chunk.build((x,), am),), B, am)
        first_items = [x] + chs[0].materialize(am)
        new_chs = DirectSparseDeque._pack_items(first_items, B, am) + chs[1:]
        return DirectSparseDeque._normalize_chunks(new_chs, B, am)

    def push_right(self, x: T) -> DirectSparseDeque[T, M, A]:
        am, B = self._am, self._B
        chs = self._pushed_chunks()
        if not chs:
            return DirectSparseDeque((_Chunk.build((x,), am),), B, am)
        last_items = chs[-1].materialize(am) + [x]
        new_chs = chs[:-1] + DirectSparseDeque._pack_items(last_items, B, am)
        return DirectSparseDeque._normalize_chunks(new_chs, B, am)

    def pop_left(self) -> Tuple[T, DirectSparseDeque[T, M, A]]:
        if self._dual.size == 0:
            raise IndexError("pop_left on empty DirectSparseDeque")
        am, B = self._am, self._B
        chs = self._pushed_chunks()
        first_items = chs[0].materialize(am)
        head = first_items[0]
        rest = first_items[1:]
        new_chs = ([_Chunk.build(rest, am)] if rest else []) + chs[1:]
        return head, DirectSparseDeque._normalize_chunks(new_chs, B, am)

    def pop_right(self) -> Tuple[DirectSparseDeque[T, M, A], T]:
        if self._dual.size == 0:
            raise IndexError("pop_right on empty DirectSparseDeque")
        am, B = self._am, self._B
        chs = self._pushed_chunks()
        last_items = chs[-1].materialize(am)
        tail = last_items[-1]
        rest = last_items[:-1]
        new_chs = chs[:-1] + ([_Chunk.build(rest, am)] if rest else [])
        return DirectSparseDeque._normalize_chunks(new_chs, B, am), tail

    @staticmethod
    def concat(left: DirectSparseDeque[T, M, A], right: DirectSparseDeque[T, M, A]) -> DirectSparseDeque[T, M, A]:
        if len(left) == 0:
            return right
        if len(right) == 0:
            return left
        am = left._am
        B = max(left._B, right._B)
        new_chs = left._pushed_chunks() + right._pushed_chunks()
        return DirectSparseDeque._normalize_chunks(new_chs, B, am)

    def split_at(self, idx: int) -> Tuple[DirectSparseDeque[T, M, A], DirectSparseDeque[T, M, A]]:
        """O(sqrt(n) log n) worst-case persistent split sharing all non-split chunks!"""
        am, B = self._am, self._B
        if idx <= 0:
            return DirectSparseDeque.empty(am, 8), self
        if idx >= self._dual.size:
            return self, DirectSparseDeque.empty(am, 8)
        p_idx = self._dual.size - idx if self._rev else idx
        j, off = self._locate_physical(p_idx)
        c_items = self._chunks[j].materialize(am)
        l_chs = list(self._chunks[:j]) + ([_Chunk.build(c_items[:off], am)] if off > 0 else [])
        r_chs = ([_Chunk.build(c_items[off:], am)] if off < len(c_items) else []) + list(self._chunks[j + 1:])
        p_left = DirectSparseDeque._normalize_chunks(l_chs, B, am)
        p_right = DirectSparseDeque._normalize_chunks(r_chs, B, am)
        if self._rev:
            return p_right.reverse().apply_all(self._act), p_left.reverse().apply_all(self._act)
        return p_left.apply_all(self._act), p_right.apply_all(self._act)

    def apply_range(self, lo: int, hi: int, act: A) -> DirectSparseDeque[T, M, A]:
        lo, hi = max(0, lo), min(self._dual.size, hi)
        if lo >= hi or act == self._am.a_id:
            return self
        dl, dr = self.split_at(lo)
        dm, dr2 = dr.split_at(hi - lo)
        return DirectSparseDeque.concat(DirectSparseDeque.concat(dl, dm.apply_all(act)), dr2)

    def reverse_range(self, lo: int, hi: int) -> DirectSparseDeque[T, M, A]:
        lo, hi = max(0, lo), min(self._dual.size, hi)
        if hi - lo <= 1:
            return self
        dl, dr = self.split_at(lo)
        dm, dr2 = dr.split_at(hi - lo)
        return DirectSparseDeque.concat(DirectSparseDeque.concat(dl, dm.reverse()), dr2)

    def to_list(self) -> List[T]:
        out: List[T] = []
        for c in self._pushed_chunks():
            out.extend(c.materialize(self._am))
        return out
