"""Baseline: the augmented interval tree with lazy offsets used by text
editors (the design of Emacs' itree.c and of VS Code-style marker trees).

A balanced tree (here a treap) keyed by low endpoint, augmented with the
maximum high endpoint of each subtree, with a lazy additive offset per subtree.
Opening a gap shifts every subtree that lies wholly beyond the gap in O(1), but
each interval that *straddles* the gap position has its high endpoint rewritten
individually.  Mutable, not persistent.
"""

import random

VISIT = [0]


class _N:
    __slots__ = ("lo", "hi", "key", "pr", "l", "r", "mx", "off")

    def __init__(self, lo, hi, key, pr):
        self.lo = lo
        self.hi = hi
        self.key = key
        self.pr = pr
        self.l = None
        self.r = None
        self.mx = hi
        self.off = 0


def _apply(t, d):
    t.lo += d
    t.hi += d
    t.mx += d
    t.off += d


def _push(t):
    if t.off:
        if t.l is not None:
            _apply(t.l, t.off)
        if t.r is not None:
            _apply(t.r, t.off)
        t.off = 0


def _pull(t):
    m = t.hi
    if t.l is not None and t.l.mx > m:
        m = t.l.mx
    if t.r is not None and t.r.mx > m:
        m = t.r.mx
    t.mx = m


def _split(t, lo, key):
    """(< (lo,key), >= (lo,key))"""
    if t is None:
        return None, None
    _push(t)
    if (t.lo, t.key) < (lo, key):
        a, b = _split(t.r, lo, key)
        t.r = a
        _pull(t)
        return t, b
    a, b = _split(t.l, lo, key)
    t.l = b
    _pull(t)
    return a, t


def _merge(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a.pr > b.pr:
        _push(a)
        a.r = _merge(a.r, b)
        _pull(a)
        return a
    _push(b)
    b.l = _merge(a, b.l)
    _pull(b)
    return b


class LazyOffsetIntervalTree:
    def __init__(self, seed=1):
        self.root = None
        self.rng = random.Random(seed)
        self.n = 0

    def insert(self, key, lo, hi):
        a, b = _split(self.root, lo, key)
        self.root = _merge(_merge(a, _N(lo, hi, key, self.rng.random())), b)
        self.n += 1

    def insert_gap(self, p, d):
        """Endpoints >= p move right by d ("before" mode)."""
        visits = 0
        stack = [self.root] if self.root is not None else []
        done = []
        while stack:
            t = stack.pop()
            visits += 1
            _push(t)
            if t.mx < p:                 # nothing below reaches the gap
                continue
            done.append(t)
            if t.lo >= p:                # node and its whole right subtree move
                t.lo += d
                t.hi += d
                if t.r is not None:
                    _apply(t.r, d)
                if t.l is not None:
                    stack.append(t.l)
            else:
                if t.hi >= p:            # a straddler: rewritten individually
                    t.hi += d
                if t.l is not None:
                    stack.append(t.l)
                if t.r is not None:
                    stack.append(t.r)
        for t in reversed(done):         # children are fixed before parents
            _pull(t)
        VISIT[0] += visits

    def stab(self, q):
        out = []
        visits = 0
        stack = [self.root] if self.root is not None else []
        while stack:
            t = stack.pop()
            visits += 1
            _push(t)
            if t.mx < q:
                continue
            if t.l is not None:
                stack.append(t.l)
            if t.lo <= q:
                if t.hi >= q:
                    out.append((t.key, t.lo, t.hi))
                if t.r is not None:
                    stack.append(t.r)
        VISIT[0] += visits
        return out
