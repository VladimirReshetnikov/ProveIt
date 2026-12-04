"""Baselines for the expiring-aggregation problem.

All of them use the same conventions as ``hourglass.Hourglass``: the monoid
is a binary operation, the identity is ``None`` and is never passed to the
operation, and the interface is insert(value, expiry) / advance(t) / query().
"""

import heapq

from hourglass import LazyTournament

__all__ = ["BruteForce", "SlotTree", "TwoStacks"]


class BruteForce:
    """Oracle: keeps the live items and folds them on every query."""

    def __init__(self, op):
        self.op = op
        self.now = 0
        self.items = []

    def __len__(self):
        return len(self.items)

    def insert(self, value, expiry):
        if expiry <= self.now:
            raise ValueError("expiry must be later than the current instant")
        self.items.append((expiry, value))

    def advance(self, t):
        if t < self.now:
            raise ValueError("the clock cannot run backwards")
        self.now = t
        self.items = [it for it in self.items if it[0] > t]

    def query(self):
        total = None
        for _, x in self.items:
            total = x if total is None else self.op(total, x)
        return total


class SlotTree:
    """Tournament tree over item slots (the FlatFAT / Reactive-Aggregator
    layout): one leaf per live item, the total at the root.  A binary heap of
    (expiry, slot) pairs finds the expired slots; its comparisons are integer
    work, not monoid work.  Insert and expiry each repair one root path, i.e.
    about log2(n) monoid operations.
    """

    def __init__(self, op, capacity=16):
        self.op = op
        self.now = 0
        self._tour = LazyTournament(op, capacity)
        self._free = list(range(self._tour.size - 1, -1, -1))
        self._heap = []

    def __len__(self):
        return len(self._heap)

    def _grow(self):
        old = self._tour
        new = LazyTournament(self.op, 2 * old.size)
        for i in range(old.size):
            v = old.get(i)
            if v is not None:
                new.set(i, v)
        self._free = list(range(new.size - 1, old.size - 1, -1))
        self._tour = new

    def insert(self, value, expiry):
        if expiry <= self.now:
            raise ValueError("expiry must be later than the current instant")
        if not self._free:
            self._grow()
        slot = self._free.pop()
        self._tour.set(slot, value)
        heapq.heappush(self._heap, (expiry, slot))

    def advance(self, t):
        if t < self.now:
            raise ValueError("the clock cannot run backwards")
        self.now = t
        heap = self._heap
        while heap and heap[0][0] <= t:
            _, slot = heapq.heappop(heap)
            self._tour.set(slot, None)
            self._free.append(slot)

    def query(self):
        return self._tour.total()


class TwoStacks:
    """The classical two-stack FIFO aggregator.  Valid only when expiries are
    non-decreasing in insertion order; used as the reference point for
    in-order streams (about three monoid operations per item)."""

    def __init__(self, op):
        self.op = op
        self.now = 0
        self._front = []          # (expiry, suffix sum), next to expire last
        self._back = []           # (expiry, value)
        self._back_sum = None
        self._last = None

    def __len__(self):
        return len(self._front) + len(self._back)

    def insert(self, value, expiry):
        if expiry <= self.now:
            raise ValueError("expiry must be later than the current instant")
        if self._last is not None and expiry < self._last:
            raise ValueError("TwoStacks needs non-decreasing expiries")
        self._last = expiry
        self._back.append((expiry, value))
        s = self._back_sum
        self._back_sum = value if s is None else self.op(s, value)

    def advance(self, t):
        if t < self.now:
            raise ValueError("the clock cannot run backwards")
        self.now = t
        front = self._front
        while True:
            while front and front[-1][0] <= t:
                front.pop()
            if front or not self._back or self._back[0][0] > t:
                return
            back = [it for it in self._back if it[0] > t]
            self._back = []
            self._back_sum = None
            run = None
            for e, x in reversed(back):
                run = x if run is None else self.op(x, run)
                front.append((e, run))

    def query(self):
        a = self._front[-1][1] if self._front else None
        b = self._back_sum
        if a is None:
            return b
        if b is None:
            return a
        return self.op(a, b)
