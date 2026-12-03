"""Gap-encoded, rank-balanced, persistent priority search tree.

One instance indexes a set of *records*.  Every record has

* a ``key`` handle  -- its position in the tree's left-to-right leaf order,
* a ``pri`` handle  -- its heap priority,

both drawn from order-maintenance arenas (``om.py``).  Nothing in the tree
shape, the heap arrangement or the routing depends on a coordinate.  Coordinates
live only in non-negative *gaps*: the coordinate of a leaf is the sum of the
gaps of all leaves up to and including it.

Shape.  Leaf-oriented weak-AVL (rank-balanced) tree: leaves have rank 0, an
internal node's rank exceeds each child's by 1 or 2, and an internal node whose
two children are leaves has rank 1.  Insertion and deletion perform at most two
rotations; all other rebalancing is rank changes, which touch no record.

Heap.  Every internal node has a *slot* holding the best record of its subtree
that is not held by a proper ancestor; a record not held by any slot stays at
its own leaf (``here``).  ``cpre`` caches the slot record's coordinate relative
to the subtree's base, so a query reads it in O(1).

Laziness.  One boolean: ``zero`` means "every gap in this subtree is 0" (the
node's own ``sum``/``cpre`` already say so, the children have not been told).

All functions are pure: they return new roots and never modify a node.
"""

from __future__ import annotations

INF = float("inf")

ALLOC = [0]          # nodes allocated            (instrumentation)
VISIT = [0]          # nodes inspected by reports (instrumentation)


class Rec:
    """A record: payload ``arc`` with a key handle and a priority handle."""

    __slots__ = ("arc", "key", "pri")

    def __init__(self, arc, key, pri):
        self.arc = arc
        self.key = key
        self.pri = pri


class Leaf:
    __slots__ = ("rec", "sum", "here", "maxk")
    leaf = True
    rank = 0
    cnt = 1
    zero = False

    def __init__(self, rec, gap, here):
        ALLOC[0] += 1
        self.rec = rec
        self.sum = gap              # a leaf's "sum" is its own gap
        self.here = here            # record currently stored at the leaf
        self.maxk = rec.key


class Node:
    __slots__ = ("rank", "l", "r", "cnt", "sum", "maxk", "slot", "cpre", "zero")
    leaf = False

    def __init__(self, rank, l, r, cnt, total, maxk, slot, cpre, zero):
        ALLOC[0] += 1
        self.rank = rank
        self.l = l
        self.r = r
        self.cnt = cnt
        self.sum = total
        self.maxk = maxk
        self.slot = slot
        self.cpre = cpre
        self.zero = zero


def _mk(rank, l, r, slot, cpre):
    return Node(rank, l, r, l.cnt + r.cnt, l.sum + r.sum, r.maxk, slot, cpre, False)


def _top(t):
    if t.leaf:
        return t.rec if t.here else None
    return t.slot


def _zeroed(t):
    """The same subtree with every gap set to zero, in O(1)."""
    if t.leaf:
        return Leaf(t.rec, 0, t.here) if t.sum else t
    if t.zero:
        return t
    return Node(t.rank, t.l, t.r, t.cnt, 0, t.maxk, t.slot, 0, True)


def _unzero(t):
    """Push a pending ``zero`` flag one level down."""
    if not t.zero:
        return t
    return Node(t.rank, _zeroed(t.l), _zeroed(t.r), t.cnt, 0, t.maxk, t.slot, 0, False)


class GapPST:
    """Operations of one priority search tree.  ``sgn=+1``: larger priority
    handle is better (max-heap); ``sgn=-1``: smaller is better (min-heap)."""

    def __init__(self, sgn: int):
        self.sgn = sgn

    # ------------------------------------------------------------------ heap
    def _better(self, a, b):
        return (a.pri.label - b.pri.label) * self.sgn > 0

    def _push(self, t, rec, c):
        """Store the loose record ``rec`` (whose leaf lies in ``t`` and is not
        ``here``) somewhere on the path to its leaf.  ``c`` is its coordinate
        relative to the base of ``t``."""
        if t.leaf:
            assert t.rec is rec and not t.here
            return Leaf(rec, t.sum, True)
        t = _unzero(t)
        s = t.slot
        if s is None:                       # nothing is stored below either
            return _mk(t.rank, t.l, t.r, rec, c)
        sc = t.cpre
        if self._better(rec, s):
            rec, c, s, sc = s, sc, rec, c
        if rec.key.label <= t.l.maxk.label:
            return _mk(t.rank, self._push(t.l, rec, c), t.r, s, sc)
        return _mk(t.rank, t.l, self._push(t.r, rec, c - t.l.sum), s, sc)

    def _pop(self, t):
        """Remove the top record of ``t``; returns (rec, coordinate, tree)."""
        if t.leaf:
            assert t.here
            return t.rec, t.sum, Leaf(t.rec, t.sum, False)
        t = _unzero(t)
        return t.slot, t.cpre, self._assemble(t.rank, t.l, t.r, ())

    def _assemble(self, rank, l, r, loose):
        """Build a valid node over valid subtrees ``l`` and ``r`` plus a few
        loose records (pairs ``(rec, c)`` with ``c`` relative to this node)."""
        best = None
        bc = 0
        for rec, c in loose:
            if rec is not None and (best is None or self._better(rec, best)):
                best, bc = rec, c
        src = 0
        tl = _top(l)
        if tl is not None and (best is None or self._better(tl, best)):
            best, src = tl, 1
        tr = _top(r)
        if tr is not None and (best is None or self._better(tr, best)):
            best, src = tr, 2
        if src == 1:
            best, bc, l = self._pop(l)
        elif src == 2:
            best, bc, r = self._pop(r)
            bc += l.sum
        for rec, c in loose:
            if rec is None or rec is best:
                continue
            if rec.key.label <= l.maxk.label:
                l = self._push(l, rec, c)
            else:
                r = self._push(r, rec, c - l.sum)
        return _mk(rank, l, r, best, bc)

    # ------------------------------------------------------------- insertion
    def insert(self, root, i, rec, x):
        """Insert ``rec`` as the leaf of index ``i`` with coordinate ``x``.
        Requires coord(i-1) <= x <= coord(i) and a key handle placed
        accordingly."""
        if root is None:
            return Leaf(rec, x, True)
        return self._push(self._ins(root, i, 0, rec, x), rec, x)

    def _ins(self, t, i, base, rec, x):
        if t.leaf:
            if i == 0:
                g = x - base
                a = Leaf(rec, g, False)
                b = Leaf(t.rec, t.sum - g, t.here)
            else:
                a = t
                b = Leaf(rec, x - (base + t.sum), False)
            return self._assemble(1, a, b, ())
        t = _unzero(t)
        if i < t.l.cnt:
            return self._fix_ins(t, self._ins(t.l, i, base, rec, x), t.r, True)
        nr = self._ins(t.r, i - t.l.cnt, base + t.l.sum, rec, x)
        return self._fix_ins(t, t.l, nr, False)

    def _fix_ins(self, t, l, r, left):
        c, s = (l, r) if left else (r, l)
        if t.rank - c.rank >= 1:
            return _mk(t.rank, l, r, t.slot, t.cpre)
        if t.rank - s.rank == 1:                    # promote
            return _mk(t.rank + 1, l, r, t.slot, t.cpre)
        x = _unzero(c)
        if left:
            a, b = x.l, x.r                         # b is the inner grandchild
            if x.rank - b.rank == 2:                # single rotation
                p2 = self._assemble(t.rank - 1, b, r, ())
                return self._assemble(x.rank, a, p2,
                                      ((t.slot, t.cpre), (x.slot, x.cpre)))
            w = _unzero(b)                          # double rotation
            x2 = self._assemble(x.rank - 1, a, w.l, ())
            p2 = self._assemble(t.rank - 1, w.r, r, ())
            return self._assemble(w.rank + 1, x2, p2,
                                  ((t.slot, t.cpre), (x.slot, x.cpre),
                                   (w.slot, w.cpre + a.sum)))
        a, b = x.l, x.r                             # a is the inner grandchild
        if x.rank - a.rank == 2:
            p2 = self._assemble(t.rank - 1, l, a, ())
            return self._assemble(x.rank, p2, b,
                                  ((t.slot, t.cpre), (x.slot, x.cpre + l.sum)))
        w = _unzero(a)
        p2 = self._assemble(t.rank - 1, l, w.l, ())
        x2 = self._assemble(x.rank - 1, w.r, b, ())
        return self._assemble(w.rank + 1, p2, x2,
                              ((t.slot, t.cpre), (x.slot, x.cpre + l.sum),
                               (w.slot, w.cpre + l.sum)))

    # -------------------------------------------------------------- deletion
    def delete(self, root, rec):
        """Remove ``rec``.  Raises KeyError if it is not in this tree."""
        if root is None:
            raise KeyError(rec)
        i, _x, g = self.locate(root, rec)
        root = self._extract(root, rec)
        if root.leaf:
            return None
        if g:
            # hand the gap to the successor so that no other coordinate moves
            root, _ = self._add_gap(root, i, -g)
            if i + 1 < root.cnt:
                root, _ = self._add_gap(root, i + 1, g)
        return self._del(root, i)

    def _extract(self, t, rec):
        """Take ``rec`` out of whichever slot holds it."""
        if t.leaf:
            if t.rec is not rec or not t.here:
                raise KeyError(rec)
            return Leaf(rec, t.sum, False)
        t = _unzero(t)
        if t.slot is rec:
            return self._assemble(t.rank, t.l, t.r, ())
        if rec.key.label <= t.l.maxk.label:
            return _mk(t.rank, self._extract(t.l, rec), t.r, t.slot, t.cpre)
        return _mk(t.rank, t.l, self._extract(t.r, rec), t.slot, t.cpre)

    def _add_gap(self, t, i, d):
        """Add ``d`` to the gap of leaf ``i``; returns (tree, key label)."""
        if t.leaf:
            return Leaf(t.rec, t.sum + d, t.here), t.rec.key.label
        t = _unzero(t)
        if i < t.l.cnt:
            l, kl = self._add_gap(t.l, i, d)
            r = t.r
        else:
            r, kl = self._add_gap(t.r, i - t.l.cnt, d)
            l = t.l
        c = t.cpre
        if t.slot is not None and t.slot.key.label >= kl:
            c += d
        return _mk(t.rank, l, r, t.slot, c), kl

    def _del(self, t, i):
        """Unlink leaf ``i`` (already extracted, gap 0) and rebalance."""
        t = _unzero(t)
        l, r = t.l, t.r
        if i < l.cnt:
            if l.leaf:
                return r if t.slot is None else self._push(r, t.slot, t.cpre)
            return self._fix_del(t, self._del(l, i), r, True)
        if r.leaf:
            return l if t.slot is None else self._push(l, t.slot, t.cpre)
        return self._fix_del(t, l, self._del(r, i - l.cnt), False)

    def _fix_del(self, t, l, r, left):
        c, s = (l, r) if left else (r, l)
        rank = t.rank
        if l.leaf and r.leaf:
            rank = 1                                # leaf-parent rule
        if rank - c.rank <= 2:
            return _mk(rank, l, r, t.slot, t.cpre)
        if rank - s.rank == 2:                      # demote
            return _mk(rank - 1, l, r, t.slot, t.cpre)
        y = _unzero(s)                              # sibling is a 1-child
        if left:
            w, v = y.l, y.r                         # w inner, v outer
        else:
            v, w = y.l, y.r
        dv = y.rank - v.rank
        dw = y.rank - w.rank
        if dv == 2 and dw == 2:                     # demote both
            y2 = _mk(y.rank - 1, y.l, y.r, y.slot, y.cpre)
            if left:
                return _mk(rank - 1, l, y2, t.slot, t.cpre)
            return _mk(rank - 1, y2, r, t.slot, t.cpre)
        if dv == 1:                                 # single rotation
            if left:
                prank = 1 if (l.leaf and w.leaf) else rank - 1
                p2 = self._assemble(prank, l, w, ())
                return self._assemble(y.rank + 1, p2, v,
                                      ((t.slot, t.cpre), (y.slot, y.cpre + l.sum)))
            prank = 1 if (w.leaf and r.leaf) else rank - 1
            p2 = self._assemble(prank, w, r, ())
            return self._assemble(y.rank + 1, v, p2,
                                  ((t.slot, t.cpre), (y.slot, y.cpre)))
        w = _unzero(w)                              # double rotation
        if left:
            p2 = self._assemble(rank - 2, l, w.l, ())
            y2 = self._assemble(y.rank - 1, w.r, v, ())
            return self._assemble(w.rank + 2, p2, y2,
                                  ((t.slot, t.cpre), (y.slot, y.cpre + l.sum),
                                   (w.slot, w.cpre + l.sum)))
        y2 = self._assemble(y.rank - 1, v, w.l, ())
        p2 = self._assemble(rank - 2, w.r, r, ())
        return self._assemble(w.rank + 2, y2, p2,
                              ((t.slot, t.cpre), (y.slot, y.cpre),
                               (w.slot, w.cpre + v.sum)))

    # ----------------------------------------------------- coordinate edits
    def remap(self, t, f, cshift, cvalue):
        """Apply the weakly monotone map ``f`` to every coordinate.

        ``cshift(lo, hi)`` returns the constant ``f(x) - x`` if it is constant
        on [lo, hi], else None.  ``cvalue(lo, hi)`` returns the constant
        ``f(x)`` if ``f`` is constant on [lo, hi], else None.  Only subtrees
        that meet a breakpoint of ``f`` are rebuilt."""
        if t is None:
            return None
        return self._remap(t, 0, 0, f, cshift, cvalue)

    def _remap(self, t, bo, bn, f, cshift, cvalue):
        hi = bo + t.sum
        s = cshift(bo, hi)
        if s is not None and s == bn - bo:      # moves rigidly with its base
            return t
        v = cvalue(bo, hi)
        if v is not None and v == bn:           # collapses onto its base
            return _zeroed(t)
        if t.leaf:
            return Leaf(t.rec, f(hi) - bn, t.here)
        t = _unzero(t)
        l = self._remap(t.l, bo, bn, f, cshift, cvalue)
        r = self._remap(t.r, bo + t.l.sum, bn + l.sum, f, cshift, cvalue)
        c = 0 if t.slot is None else f(bo + t.cpre) - bn
        return _mk(t.rank, l, r, t.slot, c)

    # --------------------------------------------------------------- queries
    def locate(self, t, rec):
        """(index, coordinate, gap) of the leaf of ``rec``; KeyError if absent."""
        if t is None:
            raise KeyError(rec)
        i = 0
        base = 0
        z = False
        kl = rec.key.label
        while not t.leaf:
            z = z or t.zero
            if kl <= t.l.maxk.label:
                t = t.l
            else:
                i += t.l.cnt
                if not z:
                    base += t.l.sum
                t = t.r
        if t.rec is not rec:
            raise KeyError(rec)
        g = 0 if z else t.sum
        return i, base + g, g

    def count(self, t, x, strict):
        """Number of leaves with coordinate < x (strict) or <= x."""
        if t is None:
            return 0
        i = 0
        base = 0
        z = False
        while not t.leaf:
            z = z or t.zero
            m = base if z else base + t.l.sum       # largest coordinate on the left
            if (m < x) if strict else (m <= x):
                i += t.l.cnt
                base = m
                t = t.r
            else:
                t = t.l
        c = base if z else base + t.sum
        return i + (1 if ((c < x) if strict else (c <= x)) else 0)

    def key_at(self, t, i):
        """Key handle of the leaf of index ``i``."""
        while not t.leaf:
            if i < t.l.cnt:
                t = t.l
            else:
                i -= t.l.cnt
                t = t.r
        return t.rec.key

    def report(self, root, a, b, thr, out):
        """Append ``(arc, coordinate)`` for every record whose coordinate lies
        in [a, b] and whose priority is at least as good as label ``thr``.
        Visits O(height + answers) nodes."""
        if root is None:
            return
        sgn = self.sgn
        stack = [(root, 0, False, False)]
        visit = 0
        while stack:
            t, base, z, inside = stack.pop()
            visit += 1
            if t.leaf:
                if t.here and (t.rec.pri.label - thr) * sgn >= 0:
                    x = base if z else base + t.sum
                    if inside or a <= x <= b:
                        out.append((t.rec.arc, x))
                continue
            s = t.slot
            if s is None or (s.pri.label - thr) * sgn < 0:
                continue                             # heap order prunes the subtree
            z = z or t.zero
            x = base if z else base + t.cpre
            if inside or a <= x <= b:
                out.append((s.arc, x))
            mid = base if z else base + t.l.sum
            if inside:
                stack.append((t.r, mid, z, True))
                stack.append((t.l, base, z, True))
                continue
            end = base if z else base + t.sum
            if end >= a and mid <= b:
                stack.append((t.r, mid, z, mid >= a and end <= b))
            if mid >= a and base <= b:
                stack.append((t.l, base, z, base >= a and mid <= b))
        VISIT[0] += visit

    def items(self, root):
        """All ``(rec, coordinate)`` pairs in leaf order."""
        out = []
        if root is None:
            return out
        stack = [(root, 0, False)]
        while stack:
            t, base, z = stack.pop()
            if t.leaf:
                out.append((t.rec, base if z else base + t.sum))
                continue
            z = z or t.zero
            stack.append((t.r, base if z else base + t.l.sum, z))
            stack.append((t.l, base, z))
        return out

    # ------------------------------------------------------------ validation
    def check(self, root):
        """Verify every structural invariant.  O(n log n); for tests."""
        if root is None:
            return 0
        stored = {}

        def walk(t, base, z, bound):
            # returns (cnt, sum, maxk, height); ``bound`` = best record above
            if t.leaf:
                g = 0 if z else t.sum
                assert g >= 0, "negative gap"
                if t.here:
                    assert bound is None or not self._better(t.rec, bound)
                    assert t.rec not in stored
                    stored[t.rec] = base + g
                return 1, g, t.rec.key, {t.rec: base + g}
            assert t.rank >= 1
            if t.zero:
                assert t.sum == 0 and t.cpre == 0
            z2 = z or t.zero
            for ch in (t.l, t.r):
                assert t.rank - ch.rank in (1, 2), "rank rule"
            if t.l.leaf and t.r.leaf:
                assert t.rank == 1, "leaf-parent rule"
            s = t.slot
            if s is not None:
                assert bound is None or not self._better(s, bound), "heap order"
            else:
                assert _top(t.l) is None and _top(t.r) is None, "hole"
            nb = s if s is not None else bound
            lc, ls, lk, lm = walk(t.l, base, z2, nb)
            rc, rs, rk, rm = walk(t.r, base + ls, z2, nb)
            assert lk.label < min(k.key.label for k in rm), "key order"
            assert t.cnt == lc + rc
            assert (0 if z2 else t.sum) == ls + rs, "sum"
            assert t.maxk is rk
            lm.update(rm)
            if s is not None:
                assert s in lm, "slot record outside its subtree"
                assert s not in stored, "record stored twice"
                stored[s] = lm[s]
                assert base + (0 if z2 else t.cpre) == lm[s], "cpre"
            return t.cnt, ls + rs, rk, lm

        cnt, _s, _k, leaves = walk(root, 0, False, None)
        assert set(stored) == set(leaves), "record lost"
        labels = [rec.key.label for rec, _ in self.items(root)]
        assert all(a < b for a, b in zip(labels, labels[1:]))
        return cnt


def height(t):
    if t is None:
        return 0
    if t.leaf:
        return 1
    return 1 + max(height(t.l), height(t.r))
