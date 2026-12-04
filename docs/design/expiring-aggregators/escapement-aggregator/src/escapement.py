"""Escapement: expiring aggregation on a ticking clock.

An expiring aggregator holds values that each enter with an expiry instant
fixed at insertion and reports the sum, under a commutative monoid, of the
values still alive.  The Escapement is meant for a clock that advances in
integer ticks.  Its cost has two parts:

    at most 2k + 1 monoid operations per inserted value, and
    an amortized tick_bound(k, W) + 2 operations per elapsed tick,

where k >= 1 is the order of the structure and W its horizon (lifetimes up
to W ticks are handled by the structure itself; longer ones are passed to
an Hourglass over epochs of W ticks).  tick_bound(1, W) = 2*ceil(log2 W),
tick_bound(2, W) grows like the iterated logarithm, and each further order
iterates the previous row: the rows of the inverse Ackermann hierarchy.

The structure is the transpose of the recursive range-product schemes of
Yao and of Alon and Schieber, run in time order.  A segment of n ticks is
cut into blocks.  A value that stays inside the current block is passed to
the segment of that block.  A value that leaves it is split into at most
three pieces: the rest of the current block (a running sum), the whole
blocks in between (a segment of lower order over block indices), and the
head of the block in which it expires (a chain of suffix sums, built when
that block starts).

The identity of the monoid is never materialized; an empty sum is None.
Only `op` touches values, so wrapping it in a counter measures the cost
model of the paper exactly.
"""

from functools import lru_cache

from hourglass import Hourglass

__all__ = ["Escapement", "block_size", "row_bound", "tick_bound", "value_bound", "depth"]

_BASE = 64          # segments of at most this many ticks are halved


def _clog2(n):
    return (n - 1).bit_length()


@lru_cache(maxsize=None)
def row_bound(order, n):
    """g_k(n): a monotone upper bound on tick_bound(k, n); it sets block sizes."""
    if order == 1:
        return 2 * _clog2(n)
    it = 0
    while n > _BASE:
        n = row_bound(order - 1, n)
        it += 1
    return 4 * it + 2 * _clog2(_BASE)


def block_size(order, n):
    """Length of the blocks of a segment of the given order over n >= 2 ticks."""
    if order == 1 or n <= _BASE:
        return (n + 1) // 2
    return row_bound(order - 1, n)


@lru_cache(maxsize=None)
def tick_bound(order, n):
    """tau_k(n): amortized monoid operations per tick of a segment (see the paper)."""
    if n <= 1:
        return 0.0
    b = block_size(order, n)
    r = -(-n // b)
    inner = max(tick_bound(order, b), tick_bound(order, n - (r - 1) * b))
    if r <= 2 or order == 1:
        return 2 + inner
    return 3 + tick_bound(order - 1, r) / b + inner


def value_bound(order):
    """Monoid operations charged to one value whose lifetime is at most the horizon."""
    return 2 * order + 1


def depth(order, n):
    """Number of nested block levels of a segment."""
    d = 0
    while n > 1:
        n = block_size(order, n)
        d += 1
    return d


class _Chain:
    """Suffix sums over the values that expire inside one block.

    Built at the start of the block from a bag {offset: sum of the values that
    expire at that offset}.  `value()` is the sum of the values whose offset
    exceeds the current position in the block.
    """

    __slots__ = ("offs", "sufs", "ptr")

    def __init__(self, op, bag):
        offs = sorted(bag)
        sufs = [None] * len(offs)
        run = None
        for i in range(len(offs) - 1, -1, -1):
            v = bag[offs[i]]
            run = v if run is None else op(v, run)
            sufs[i] = run
        self.offs = offs
        self.sufs = sufs
        self.ptr = 0

    def advance(self, x):
        """Move to position x; True if a value expired on the way."""
        offs = self.offs
        p0 = p = self.ptr
        n = len(offs)
        while p < n and offs[p] <= x:
            p += 1
        self.ptr = p
        return p != p0

    def value(self):
        p = self.ptr
        return self.sufs[p] if p < len(self.sufs) else None


class _Segment:
    """Expiring aggregation over the local instants 0 .. n-1.

    The local clock is c, 0 <= c < n.  insert(v, e) needs c < e <= n and makes
    v part of total() while the clock is below e.  The owner discards the
    segment when the clock would reach n.
    """

    __slots__ = ("op", "order", "n", "c", "b", "end", "inner", "bags", "chain", "mid", "cache")

    def __init__(self, op, order, n, c):
        self.op = op
        self.order = order
        self.n = n
        self.c = c
        self.b = block_size(order, n) if n > 1 else 1
        self.end = None       # sum of the values that live to the end of the segment
        self.inner = None     # segment of the current block
        self.bags = None      # block index -> {offset: sum}, for blocks not yet started
        self.chain = None     # chain of the current block
        self.mid = None       # segment of order-1 over block indices
        self.cache = None     # total(); maintained only when this segment is a `mid`

    def insert(self, v, e):
        op = self.op
        if e == self.n:
            self.end = v if self.end is None else op(self.end, v)
            return
        b = self.b
        i = self.c // b
        j = (e - 1) // b              # block of the last instant at which v is alive
        if j == i:
            self._inner(i).insert(v, e - i * b)
            return
        if j == i + 1:
            inner = self._inner(i)
            inner.insert(v, inner.n)          # the rest of the current block
        else:
            mid = self.mid
            if mid is None:
                mid = self.mid = _Segment(op, self.order - 1, -(-self.n // b), i)
            mid.insert(v, j)                  # block instants i .. j-1
            mid.cache = v if mid.cache is None else op(mid.cache, v)
        bags = self.bags
        if bags is None:
            bags = self.bags = {}
        bag = bags.get(j)
        if bag is None:
            bag = bags[j] = {}
        o = e - j * b
        old = bag.get(o)
        bag[o] = v if old is None else op(old, v)

    def _inner(self, i):
        inner = self.inner
        if inner is None:
            b = self.b
            inner = self.inner = _Segment(self.op, self.order, min(b, self.n - i * b),
                                          self.c - i * b)
        return inner

    def advance(self, c):
        """Move the local clock to c, with self.c < c < n.

        Returns False only if no value of this segment expired on the way; the
        owner may then keep a sum that it has cached.
        """
        b = self.b
        i0 = self.c // b
        i1 = c // b
        self.c = c
        x = c - i1 * b
        if i1 == i0:
            changed = False
            if self.inner is not None:
                changed = self.inner.advance(x)
            if self.chain is not None and self.chain.advance(x):
                changed = True
            return changed
        # A block boundary.  Values of the old block either died with it or continue
        # in `mid` or in a bag; we do not track which, and report a change if the
        # old block held anything.
        changed = self.inner is not None or self.chain is not None
        self.inner = None
        bag = None
        bags = self.bags
        if bags:
            bag = bags.pop(i1, None)
            if i1 > i0 + 1:
                for j in [j for j in bags if j < i1]:
                    del bags[j]
                    changed = True
        if bag:
            self.chain = _Chain(self.op, bag)
            if self.chain.advance(x):
                changed = True
        else:
            self.chain = None
        mid = self.mid
        if mid is not None and mid.advance(i1):
            changed = True
            mid.cache = mid.total()
            if mid.cache is None:
                self.mid = None
        return changed

    def total(self):
        op = self.op
        t = self.end
        ch = self.chain
        if ch is not None:
            v = ch.value()
            if v is not None:
                t = v if t is None else op(t, v)
        mid = self.mid
        if mid is not None:
            v = mid.cache
            if v is not None:
                t = v if t is None else op(t, v)
        inner = self.inner
        if inner is not None:
            v = inner.total()
            if v is not None:
                t = v if t is None else op(t, v)
        return t


class Escapement:
    """Expiring aggregation over a commutative monoid, driven by integer ticks.

    insert(value, expiry)   expiry > now; the value is alive while now < expiry
    advance(t)              moves the clock forward to t
    tick()                  advance(now + 1)
    query()                 the sum of the live values, or None if there are none

    horizon   lifetimes up to this many ticks stay inside the structure; a value
              that outlives the next epoch boundary by more than a whole epoch is
              also registered in an Hourglass whose clock counts epochs
    order     1 gives the transposed disjoint sparse table (two operations per
              value, 2*ceil(log2 horizon) per tick); 2 replaces the logarithm by
              an iterated logarithm; higher orders iterate further
    """

    def __init__(self, op, horizon=1 << 16, order=2, start=0):
        if horizon < 1 or order < 1:
            raise ValueError("horizon and order must be positive")
        self._op = op
        self._w = horizon
        self._order = order
        self.now = start
        self._epoch = start // horizon
        self._inner = None
        self._bags = {}
        self._chain = None
        self._far = None
        self._cache = None
        self._valid = True
        self.inserted = 0

    @property
    def horizon(self):
        return self._w

    @property
    def order(self):
        return self._order

    def insert(self, value, expiry):
        if expiry <= self.now:
            raise ValueError("expiry must lie in the future")
        op = self._op
        w = self._w
        i = self._epoch
        j = (expiry - 1) // w
        inner = self._inner
        if inner is None and j <= i + 1:
            inner = self._inner = _Segment(op, self._order, w, self.now - i * w)
        if j == i:
            inner.insert(value, expiry - i * w)
        else:
            if j == i + 1:
                inner.insert(value, w)
            else:
                far = self._far
                if far is None:
                    far = self._far = Hourglass(op, start=i)
                far.insert(value, j)
            bag = self._bags.get(j)
            if bag is None:
                bag = self._bags[j] = {}
            o = expiry - j * w
            old = bag.get(o)
            bag[o] = value if old is None else op(old, value)
        if self._valid:
            self._cache = value if self._cache is None else op(self._cache, value)
        self.inserted += 1

    def advance(self, t):
        if t < self.now:
            raise ValueError("the clock cannot go back")
        if t == self.now:
            return
        w = self._w
        i0 = self._epoch
        i1 = t // w
        x = t - i1 * w
        self.now = t
        if i1 == i0:
            # the cached sum stays valid unless a value expired
            if self._inner is not None and self._inner.advance(x):
                self._valid = False
            if self._chain is not None and self._chain.advance(x):
                self._valid = False
            return
        if self._inner is not None or self._chain is not None:
            self._valid = False
        self._epoch = i1
        self._inner = None
        bags = self._bags
        bag = bags.pop(i1, None)
        if bags and i1 > i0 + 1:
            for j in [j for j in bags if j < i1]:
                del bags[j]
                self._valid = False
        if bag:
            self._chain = _Chain(self._op, bag)
            if self._chain.advance(x):
                self._valid = False
        else:
            self._chain = None
        far = self._far
        if far is not None:
            live = len(far)
            far.advance(i1)
            if len(far) != live:
                self._valid = False
                if len(far) == 0:
                    self._far = None

    def tick(self):
        self.advance(self.now + 1)

    def query(self):
        if not self._valid:
            op = self._op
            t = None
            if self._chain is not None:
                t = self._chain.value()
            if self._far is not None:
                v = self._far.query()
                if v is not None:
                    t = v if t is None else op(t, v)
            if self._inner is not None:
                v = self._inner.total()
                if v is not None:
                    t = v if t is None else op(t, v)
            self._cache = t
            self._valid = True
        return self._cache
