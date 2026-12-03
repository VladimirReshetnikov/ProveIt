"""Standard Persistent Priority Search Queue Baseline (matching Durable7's
PrioritySearchQueue / Hinze's key-ordered PSQ without lazy monotone actions
or pruned join-based batch eviction).
"""

from __future__ import annotations

from typing import Generic, Iterable, List, Optional, Tuple, TypeVar

from monotone_psq import MonotonePriorityAction, MonotonePrioritySearchQueue

K = TypeVar("K")
P = TypeVar("P")
V = TypeVar("V")
A = TypeVar("A")


class StandardPSQBaseline(Generic[K, P, V, A]):
    """Standard persistent PSQ baseline:
      - find_min: O(1)
      - lookup / upsert / delete / delete_min / range_min: O(log n)
      - transform_all: Theta(n) (must rebuild all entries)
      - transform_key_range: Theta(r log n) (must update each key in [k1, k2])
      - extract_at_most: Theta(r log n) (repeated delete_min)
    """

    def __init__(self, ops: MonotonePriorityAction[P, A], inner: MonotonePrioritySearchQueue[K, P, V, A]) -> None:
        self._ops = ops
        self._inner = inner

    @classmethod
    def from_entries(cls, ops: MonotonePriorityAction[P, A], entries: Iterable[Tuple[K, P, V]]) -> StandardPSQBaseline[K, P, V, A]:
        return cls(ops, MonotonePrioritySearchQueue.from_entries(ops, entries))

    def __len__(self) -> int:
        return len(self._inner)

    def find_min(self) -> Tuple[K, P, V]:
        return self._inner.find_min()

    def lookup(self, key: K) -> Optional[Tuple[P, V]]:
        return self._inner.lookup(key)

    def upsert(self, key: K, prio: P, val: V) -> StandardPSQBaseline[K, P, V, A]:
        return StandardPSQBaseline(self._ops, self._inner.upsert(key, prio, val))

    def delete(self, key: K) -> StandardPSQBaseline[K, P, V, A]:
        return StandardPSQBaseline(self._ops, self._inner.delete(key))

    def delete_min(self) -> Tuple[Tuple[K, P, V], StandardPSQBaseline[K, P, V, A]]:
        e, rest = self._inner.delete_min()
        return e, StandardPSQBaseline(self._ops, rest)

    def range_min(self, k1: K, k2: K) -> Optional[Tuple[K, P, V]]:
        return self._inner.range_min(k1, k2)

    def transform_all(self, action: A) -> StandardPSQBaseline[K, P, V, A]:
        # Standard PSQ has no lazy action tags: must enumerate & rebuild all n entries
        all_entries = self._inner.at_most(float("inf"))  # type: ignore[arg-type]
        rebuilt = [(k, self._ops.apply(action, p), v) for k, p, v in all_entries]
        return StandardPSQBaseline.from_entries(self._ops, rebuilt)

    def transform_key_range(self, k1: K, k2: K, action: A) -> StandardPSQBaseline[K, P, V, A]:
        # Standard PSQ updates each key in [k1, k2] individually
        all_entries = self._inner.at_most(float("inf"))  # type: ignore[arg-type]
        cur = self._inner
        for k, p, v in all_entries:
            if k1 <= k <= k2:  # type: ignore[operator]
                cur = cur.upsert(k, self._ops.apply(action, p), v)
        return StandardPSQBaseline(self._ops, cur)

    def extract_at_most(self, p_max: P) -> Tuple[List[Tuple[K, P, V]], StandardPSQBaseline[K, P, V, A]]:
        # Standard PSQ evicts via repeated delete_min: Theta(r log n)
        evicted: List[Tuple[K, P, V]] = []
        cur = self._inner
        while not cur.is_empty():
            k, p, v = cur.find_min()
            if p > p_max:  # type: ignore[operator]
                break
            e, cur = cur.delete_min()
            evicted.append(e)
        evicted.sort(key=lambda t: t[0])  # type: ignore[arg-type, return-value]
        return evicted, StandardPSQBaseline(self._ops, cur)
