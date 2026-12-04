"""Hourglass aggregator: a monotone priority queue with a monoid total.

The structure maintains a multiset of values, each with an integer expiry
instant fixed at insertion, under

    insert(value, expiry)     expiry > now
    advance(t)                t >= now; every item with expiry <= t expires
    query()                   the monoid sum of all live values

for an arbitrary *commutative* monoid given only as a binary operation.
The identity element is represented by ``None`` and is never passed to the
operation, so a wrapped operation counts exactly the monoid work done.

Cost (see the paper): amortized O(log K) monoid operations per inserted
item, where K <= min(bits, log2(lmax / lmin) + 4) is the number of
simultaneously occupied levels; queries cost no monoid operation unless a
value expired since the previous query.

Representation.  Level j in [0, bits) owns at most one *hourglass* at a
time, centred at the odd multiple m of 2**j with now in [m - 2**j, m + 2**j).
An item (expiry e) inserted at time `now` is anchored at the roundest
instant of (now, e], i.e. at level j = msb(now XOR e), centre (e >> j) << j.
Before the centre the hourglass *fills* (one running sum); at the centre it
*flips*: survivors are sorted by expiry and the sums of the latest-expiring
k of them are stored for every k, after which the hourglass *drains* by
truncating these arrays.  The level
values are combined by a lazily repaired tournament tree.
"""

__all__ = ["Hourglass", "LazyTournament"]

_NEVER = 1 << 200          # "no pending event" sentinel, larger than any instant


class LazyTournament:
    """Complete binary tree over `leaves` slots holding monoid values.

    ``set`` only marks the root path dirty; ``total`` recomputes dirty nodes.
    A dirty node always has a dirty parent, so marking stops early.  The
    operation is applied only to two non-empty operands.
    """

    __slots__ = ("op", "size", "val", "dirty")

    def __init__(self, op, leaves):
        size = 1
        while size < leaves:
            size *= 2
        self.op = op
        self.size = size
        self.val = [None] * (2 * size)
        self.dirty = [False] * size        # internal nodes 1 .. size-1

    def set(self, i, value):
        size = self.size
        self.val[size + i] = value
        k = (size + i) >> 1
        dirty = self.dirty
        while k and not dirty[k]:
            dirty[k] = True
            k >>= 1

    def get(self, i):
        return self.val[self.size + i]

    def total(self):
        if self.size == 1:
            return self.val[1]
        if self.dirty[1]:
            self._clean(1)
        return self.val[1]

    def _clean(self, k):
        size, val, dirty = self.size, self.val, self.dirty
        left, right = 2 * k, 2 * k + 1
        if left < size:
            if dirty[left]:
                self._clean(left)
            if dirty[right]:
                self._clean(right)
        a, b = val[left], val[right]
        if a is None:
            val[k] = b
        elif b is None:
            val[k] = a
        else:
            val[k] = self.op(a, b)
        dirty[k] = False


class Hourglass:
    """Expiring aggregator over a commutative monoid (see module docstring).

    Parameters
    ----------
    op : callable(a, b) -> a (+) b, commutative and associative.
    bits : width of the clock; instants are integers in [0, 2**bits).
    chains : if False, a flip re-inserts its survivors instead of building a
        suffix chain.  This is the "aggregating radix heap" ablation used in
        the experiments; it is correct but costs O(bits) operations per item.
    start : initial clock value.
    """

    FILL, DRAIN = 1, 2

    def __init__(self, op, bits=64, chains=True, start=0):
        self.op = op
        self.bits = bits
        self.chains = chains
        self.now = start
        self._tour = LazyTournament(op, bits)
        self._phase = [0] * bits           # 0 empty, FILL, DRAIN
        self._center = [0] * bits
        self._items = [None] * bits        # FILL: list of (expiry, value)
        self._acc = [None] * bits          # FILL: running sum
        self._exp = [None] * bits          # DRAIN: live expiries, latest first
        self._chain = [None] * bits        # DRAIN: chain[k] = sum of the k+1 latest
        self._due = [_NEVER] * bits        # next instant at which the level changes
        self._occ = 0                      # bitmask of non-empty levels
        self._min_due = _NEVER
        self._tot = None                   # cached total
        self._tot_valid = True
        self._size = 0
        # instrumentation
        self.flips = 0
        self.max_levels = 0

    # ------------------------------------------------------------------ API

    def __len__(self):
        return self._size

    def occupied_levels(self):
        return bin(self._occ).count("1")

    def insert(self, value, expiry):
        now = self.now
        if expiry <= now:
            raise ValueError("expiry must be later than the current instant")
        j = (now ^ expiry).bit_length() - 1          # highest differing bit
        if j >= self.bits:
            raise ValueError("expiry exceeds the clock width")
        m = (expiry >> j) << j                       # roundest instant of (now, expiry]
        if self._phase[j] == 0:
            self._phase[j] = self.FILL
            self._center[j] = m
            self._items[j] = []
            self._acc[j] = None
            self._due[j] = m
            self._occ |= 1 << j
            if m < self._min_due:
                self._min_due = m
            k = bin(self._occ).count("1")
            if k > self.max_levels:
                self.max_levels = k
        else:
            # a non-empty level always holds the hourglass that covers `now`,
            # and while it drains, bit j of `now` is 1, so nothing maps to it
            assert self._phase[j] == self.FILL and self._center[j] == m
        self._items[j].append((expiry, value))
        acc = self._acc[j]
        acc = value if acc is None else self.op(acc, value)
        self._acc[j] = acc
        self._tour.set(j, acc)
        if self._tot_valid:                          # growth is additive
            tot = self._tot
            self._tot = value if tot is None else self.op(tot, value)
        self._size += 1

    def advance(self, t):
        if t < self.now:
            raise ValueError("the clock cannot run backwards")
        self.now = t
        if t < self._min_due:
            return
        occ = self._occ
        due = self._due
        while occ:
            low = occ & -occ
            occ ^= low
            j = low.bit_length() - 1
            if due[j] <= t:
                if self._phase[j] == self.FILL:
                    self._flip(j, t)
                else:
                    self._drain(j, t)
        occ = self._occ
        best = _NEVER
        while occ:
            low = occ & -occ
            occ ^= low
            d = due[low.bit_length() - 1]
            if d < best:
                best = d
        self._min_due = best

    def query(self):
        if not self._tot_valid:
            self._tot = self._tour.total()
            self._tot_valid = True
        return self._tot

    def next_event(self):
        """Earliest instant at which some level changes (flip or expiry)."""
        return None if self._min_due == _NEVER else self._min_due

    # ------------------------------------------------------------ internals

    def _clear(self, j):
        self._phase[j] = 0
        self._items[j] = None
        self._acc[j] = None
        self._exp[j] = None
        self._chain[j] = None
        self._due[j] = _NEVER
        self._occ &= ~(1 << j)
        self._tour.set(j, None)
        self._tot_valid = False

    def _flip(self, j, t):
        """The clock reached the centre of the level-j hourglass."""
        self.flips += 1
        items = self._items[j]
        survivors = [it for it in items if it[0] > t]
        dropped = len(items) - len(survivors)
        self._size -= dropped
        if not survivors:
            self._clear(j)
            return
        if not self.chains:                          # ablation: redistribute
            self._size -= len(survivors)
            self._clear(j)
            for e, x in survivors:
                self.insert(x, e)
            return
        # Chain order: latest expiry first, so that the live items are always
        # a prefix of both arrays and draining is a truncation.
        survivors.sort(key=_expiry, reverse=True)
        g = len(survivors)
        chain = [None] * g                           # chain[k] = sum of survivors[0..k]
        op = self.op
        run = None
        last = g - 1 if dropped == 0 else g          # the full sum is already known
        for k in range(last):
            x = survivors[k][1]
            run = x if run is None else op(x, run)
            chain[k] = run
        if dropped == 0:
            chain[g - 1] = self._acc[j]
        self._phase[j] = self.DRAIN
        self._items[j] = None
        self._acc[j] = None
        self._exp[j] = [it[0] for it in survivors]   # non-increasing
        self._chain[j] = chain
        self._due[j] = self._exp[j][-1]
        if dropped:
            self._tour.set(j, chain[-1])
            self._tot_valid = False

    def _drain(self, j, t):
        exp = self._exp[j]
        lo, hi = 0, len(exp)                         # count the entries with expiry > t
        while lo < hi:
            mid = (lo + hi) >> 1
            if exp[mid] > t:
                lo = mid + 1
            else:
                hi = mid
        self._size -= len(exp) - lo
        if lo == 0:
            self._clear(j)
            return
        chain = self._chain[j]
        del exp[lo:]
        del chain[lo:]
        self._due[j] = exp[-1]
        self._tour.set(j, chain[-1])
        self._tot_valid = False


def _expiry(item):
    return item[0]
