"""Persistent elastic interval map.

A set of closed intervals [lo, hi] on a coordinate line that can itself be
edited: ``insert_gap`` opens a gap in the line and ``delete_gap`` removes a
stretch of it, moving every endpoint accordingly.

    insert / remove / endpoints        O(log n)
    insert_gap / delete_gap            O(log n), however many intervals
                                       straddle the edit position
    stab / overlap                     O(log n + k) for k answers
    count_stab                         O(log n)

Every operation returns a new map and leaves the old one valid; a version
shares all but O(log n) nodes with its predecessor.

Representation.  Two gap-encoded priority search trees (``pst.py``):

    L   leaves = intervals in order of low endpoint,  heap = largest  high
    H   leaves = intervals in order of high endpoint, heap = smallest low

Heap priorities are handles in two shared order-maintenance lists (``om.py``),
one for low endpoints and one for high endpoints.  A coordinate edit is a
weakly monotone map of the line, so it preserves both orders: it rewrites
O(log n) gaps and touches no heap, no handle and no interval record.
"""

from __future__ import annotations

from .om import OrderList
from .pst import GapPST, Rec, INF

_PL = GapPST(+1)        # heap on high endpoint, larger is better
_PH = GapPST(-1)        # heap on low endpoint, smaller is better


class Interval:
    """Identity of one stored interval.  Valid in every version that contains
    it; its endpoints are a property of a version, not of the handle."""

    __slots__ = ("id", "value", "_rl", "_rh")

    def __repr__(self) -> str:          # pragma: no cover - debugging aid
        return f"Interval#{self.id}({self.value!r})"


class _Arena:
    __slots__ = ("lows", "highs", "next_id")

    def __init__(self):
        self.lows = OrderList()
        self.highs = OrderList()
        self.next_id = 0


def _no_const(lo, hi):
    return None


class ElasticIntervalMap:
    __slots__ = ("_arena", "_L", "_H")

    def __init__(self, arena=None, L=None, H=None):
        self._arena = arena if arena is not None else _Arena()
        self._L = L
        self._H = H

    # ------------------------------------------------------------- basics
    @staticmethod
    def empty() -> "ElasticIntervalMap":
        return ElasticIntervalMap()

    def __len__(self) -> int:
        return 0 if self._L is None else self._L.cnt

    def __contains__(self, iv: Interval) -> bool:
        try:
            _PL.locate(self._L, iv._rl)
            return True
        except KeyError:
            return False

    # ------------------------------------------------------------ updates
    def insert(self, lo, hi, value=None):
        """Add the interval [lo, hi].  Returns ``(new_map, handle)``."""
        if not 0 <= lo <= hi:
            raise ValueError("need 0 <= lo <= hi")
        ar = self._arena
        L, H = self._L, self._H
        # position among equal coordinates: after all of them
        il = _PL.count(L, lo, False)
        ih = _PH.count(H, hi, False)
        klo = ar.lows.insert_after(_PL.key_at(L, il - 1) if il else ar.lows.head)
        khi = ar.highs.insert_after(_PH.key_at(H, ih - 1) if ih else ar.highs.head)
        iv = Interval()
        iv.id = ar.next_id
        ar.next_id += 1
        iv.value = value
        iv._rl = Rec(iv, klo, khi)
        iv._rh = Rec(iv, khi, klo)
        return (ElasticIntervalMap(ar, _PL.insert(L, il, iv._rl, lo),
                                   _PH.insert(H, ih, iv._rh, hi)), iv)

    def remove(self, iv: Interval) -> "ElasticIntervalMap":
        """Remove an interval by handle.  KeyError if it is not in this version."""
        return ElasticIntervalMap(self._arena, _PL.delete(self._L, iv._rl),
                                  _PH.delete(self._H, iv._rh))

    def insert_gap(self, p, d, mode="before") -> "ElasticIntervalMap":
        """Open a gap of width ``d`` at coordinate ``p``.

        Endpoints greater than ``p`` move right by ``d``; smaller ones stay.
        ``mode`` decides endpoints exactly at ``p``:

            "before"  both kinds move   (the gap opens before position p)
            "after"   neither moves     (the gap opens after position p)
            "inside"  highs move, lows stay (an interval touching p absorbs it)
        """
        if d < 0 or p < 0:
            raise ValueError("need p >= 0 and d >= 0")
        if d == 0 or self._L is None:
            return self
        if mode not in ("before", "after", "inside"):
            raise ValueError(mode)

        def f_ge(x):
            return x + d if x >= p else x

        def s_ge(lo, hi):
            return 0 if hi < p else (d if lo >= p else None)

        def f_gt(x):
            return x + d if x > p else x

        def s_gt(lo, hi):
            return 0 if hi <= p else (d if lo > p else None)

        fl, sl = (f_ge, s_ge) if mode == "before" else (f_gt, s_gt)
        fh, sh = (f_gt, s_gt) if mode == "after" else (f_ge, s_ge)
        return ElasticIntervalMap(self._arena,
                                  _PL.remap(self._L, fl, sl, _no_const),
                                  _PH.remap(self._H, fh, sh, _no_const))

    def delete_gap(self, p, d) -> "ElasticIntervalMap":
        """Remove the stretch [p, p+d] of the line: endpoints inside it land on
        ``p``, endpoints beyond it move left by ``d``."""
        if d < 0 or p < 0:
            raise ValueError("need p >= 0 and d >= 0")
        if d == 0 or self._L is None:
            return self
        q = p + d

        def f(x):
            return x if x <= p else (p if x <= q else x - d)

        def s(lo, hi):
            return 0 if hi <= p else (-d if lo >= q else None)

        def v(lo, hi):
            return p if (lo >= p and hi <= q) else None

        return ElasticIntervalMap(self._arena, _PL.remap(self._L, f, s, v),
                                  _PH.remap(self._H, f, s, v))

    # ------------------------------------------------------------ queries
    def endpoints(self, iv: Interval):
        """Current ``(lo, hi)`` of an interval in this version."""
        return _PL.locate(self._L, iv._rl)[1], _PH.locate(self._H, iv._rh)[1]

    def count_stab(self, q) -> int:
        """Number of intervals containing ``q``."""
        return _PL.count(self._L, q, False) - _PH.count(self._H, q, True)

    def _lows(self, a, b):
        """(interval, lo) for every interval with lo <= b and hi >= a."""
        out = []
        H = self._H
        if H is None:
            return out
        j = _PH.count(H, a, True)               # highs strictly below a
        if j == H.cnt:
            return out
        _PL.report(self._L, -INF, b, _PH.key_at(H, j).label, out)
        return out

    def _highs(self, a, b):
        """(interval, hi) for every interval with lo <= b and hi >= a."""
        out = []
        L = self._L
        if L is None:
            return out
        j = _PL.count(L, b, False)              # lows at most b
        if j == 0:
            return out
        _PH.report(self._H, a, INF, _PL.key_at(L, j - 1).label, out)
        return out

    def overlap(self, a, b):
        """All ``(interval, lo, hi)`` with lo <= b and hi >= a (a <= b)."""
        lows = self._lows(a, b)
        if not lows:
            return []
        hi_of = dict(self._highs(a, b))
        return [(iv, lo, hi_of[iv]) for iv, lo in lows]

    def stab(self, q):
        """All ``(interval, lo, hi)`` with lo <= q <= hi."""
        return self.overlap(q, q)

    def stab_lows(self, q):
        """All ``(interval, lo)`` with lo <= q <= hi; one tree, no join."""
        return self._lows(q, q)

    def items(self):
        """All ``(interval, lo, hi)`` in order of low endpoint.  O(n)."""
        hi_of = {rec.arc: x for rec, x in _PH.items(self._H)}
        return [(rec.arc, x, hi_of[rec.arc]) for rec, x in _PL.items(self._L)]

    # --------------------------------------------------------- validation
    def check(self) -> None:
        n = _PL.check(self._L)
        assert n == _PH.check(self._H)
        hi_of = {rec.arc: x for rec, x in _PH.items(self._H)}
        for rec, lo in _PL.items(self._L):
            assert lo <= hi_of[rec.arc], "inverted interval"
