"""Order-maintenance arena.

A single, shared, *mutable* total order over opaque handles.  Handles are only
ever inserted (immediately after an existing handle) and compared.  The order
between two handles never changes once both exist; only the integer labels that
witness the order may be rewritten.  That is what makes the arena safe to share
between persistent versions: every version sees the same order.

The labelling scheme is the tag-range relabelling algorithm of Bender, Cole,
Demaine, Farach-Colton and Zito (ESA 2002): O(log M) amortized label writes per
insertion for M handles, O(1) comparison.  A worst-case O(1) structure (Dietz
and Sleator 1987) can be substituted without touching any client code; the
paper states its bounds against that abstract interface.
"""

from __future__ import annotations

BITS = 96                      # label universe is [0, 2**BITS)
UNIVERSE = 1 << BITS
T = 1.5                        # density base, 1 < T < 2


class Handle:
    """An element of the order.  Compare two handles by their ``label``."""

    __slots__ = ("label", "prev", "next")

    def __init__(self, label: int):
        self.label = label
        self.prev = None
        self.next = None

    def __repr__(self) -> str:          # pragma: no cover - debugging aid
        return f"Handle({self.label})"


class OrderList:
    """Total order with ``insert_after`` and O(1) comparison by label."""

    __slots__ = ("head", "size", "label_writes", "rebalances")

    def __init__(self) -> None:
        self.head = Handle(0)           # sentinel, smaller than every handle
        self.size = 1
        self.label_writes = 0           # instrumentation
        self.rebalances = 0

    def insert_after(self, x: Handle) -> Handle:
        nxt = x.next
        hi = nxt.label if nxt is not None else UNIVERSE
        if hi - x.label < 2:
            self._rebalance(x)
            nxt = x.next
            hi = nxt.label if nxt is not None else UNIVERSE
        y = Handle(x.label + ((hi - x.label) >> 1))
        y.prev = x
        y.next = nxt
        x.next = y
        if nxt is not None:
            nxt.prev = y
        self.size += 1
        self.label_writes += 1
        return y

    def _rebalance(self, x: Handle) -> None:
        """Relabel the smallest enclosing tag range that is sparse enough."""
        self.rebalances += 1
        first = last = x
        count = 1
        thresh = 1.0
        i = 0
        while True:
            i += 1
            size = 1 << i
            lo = x.label & ~(size - 1)
            hi = lo + size
            p = first.prev
            while p is not None and p.label >= lo:
                first = p
                count += 1
                p = p.prev
            q = last.next
            while q is not None and q.label < hi:
                last = q
                count += 1
                q = q.next
            thresh *= 2.0 / T
            if count <= thresh or i == BITS:
                break
        step = size // count
        if step < 2:                    # pragma: no cover - universe exhausted
            raise OverflowError("order-maintenance label universe exhausted")
        node = first
        label = lo
        for _ in range(count):
            node.label = label
            label += step
            node = node.next
        self.label_writes += count
