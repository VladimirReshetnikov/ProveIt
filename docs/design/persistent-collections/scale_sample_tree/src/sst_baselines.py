"""
Baselines for ScaleSampleTree:
  1. StandardSumTreeBaseline: Persistent key-ordered AVL sum-tree WITHOUT lazy
     multiplicative scaling, Binomial-Split batch sampling, or pruned extraction.
  2. AliasTableBaseline: Walker-Vose O(1) Alias Table (requires O(n) rebuild on
     every mutation or range scale and O(m) draws for batch sampling).
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Dict, Generic, List, Optional, Tuple, TypeVar

from scale_sample_tree import ScaleSampleTree, _Node, _h, _sz, _wt, _make, _balance, _join_disjoint

K = TypeVar("K")
V = TypeVar("V")


class StandardSumTreeBaseline(Generic[K, V]):
    """
    Standard persistent weight-augmented AVL tree:
      - O(log n) lookup, upsert, delete, sample_one, range_weight
      - O(n) / O(s log n) scale_all and scale_key_range (eager traversal)
      - O(m log n) sample_batch and sample_range_batch (m independent tree walks)
      - O(n) sample_poisson and O(n + r log n) extract_poisson
    """

    __slots__ = ("_inner",)

    def __init__(self, _inner: Optional[ScaleSampleTree[K, V]] = None) -> None:
        self._inner = _inner if _inner is not None else ScaleSampleTree.empty()

    @classmethod
    def empty(cls) -> StandardSumTreeBaseline[K, V]:
        return cls(ScaleSampleTree.empty())

    def __len__(self) -> int:
        return len(self._inner)

    @property
    def total_weight(self) -> float:
        return self._inner.total_weight

    def lookup(self, key: K) -> Optional[Tuple[float, V]]:
        return self._inner.lookup(key)

    def upsert(self, key: K, weight: float, value: V) -> StandardSumTreeBaseline[K, V]:
        return StandardSumTreeBaseline(self._inner.upsert(key, weight, value))

    def delete(self, key: K) -> StandardSumTreeBaseline[K, V]:
        return StandardSumTreeBaseline(self._inner.delete(key))

    def scale_all(self, factor: float) -> StandardSumTreeBaseline[K, V]:
        t = ScaleSampleTree.empty()
        for k, w, v in self._inner.items():
            t = t.upsert(k, w * factor, v)
        return StandardSumTreeBaseline(t)

    def scale_key_range(self, k_lo: K, k_hi: K, factor: float) -> StandardSumTreeBaseline[K, V]:
        t = self._inner
        for k, w, v in self._inner.items():
            if k_lo <= k <= k_hi:
                t = t.upsert(k, w * factor, v)
        return StandardSumTreeBaseline(t)

    def sample_one(self, rng: Optional[random.Random] = None) -> Optional[Tuple[K, float, V]]:
        return self._inner.sample_one(rng)

    def sample_batch(
        self, m: int, rng: Optional[random.Random] = None
    ) -> List[Tuple[K, int, float, V]]:
        r = rng if rng is not None else random
        counts: Dict[K, Tuple[int, float, V]] = {}
        for _ in range(m):
            draw = self._inner.sample_one(r)
            if draw is None:
                break
            k, w, v = draw
            if k in counts:
                c, cw, cv = counts[k]
                counts[k] = (c + 1, cw, cv)
            else:
                counts[k] = (1, w, v)
        return [(k, counts[k][0], counts[k][1], counts[k][2]) for k in sorted(counts.keys())]

    def extract_poisson(
        self, rate: float, rng: Optional[random.Random] = None
    ) -> Tuple[List[Tuple[K, int, float, V]], StandardSumTreeBaseline[K, V]]:
        r = rng if rng is not None else random
        out: List[Tuple[K, int, float, V]] = []
        t = self._inner
        for k, w, v in self._inner.items():
            if w <= 0.0:
                continue
            p_inc = -math.expm1(-rate * w)
            if r.random() < p_inc:
                out.append((k, 1, w, v))
                t = t.delete(k)
        return out, StandardSumTreeBaseline(t)


class AliasTableBaseline(Generic[K, V]):
    """Walker-Vose O(1) Alias Table (O(n) build/rebuild, O(m) batch draw)."""

    def __init__(self, items: List[Tuple[K, float, V]]) -> None:
        self.items = list(items)
        self.n = len(items)
        self.total_weight = sum(w for _, w, _ in items)
        self.prob = [0.0] * self.n
        self.alias = [0] * self.n
        if self.n == 0 or self.total_weight <= 0.0:
            return
        scaled = [w * self.n / self.total_weight for _, w, _ in items]
        small = [i for i, p in enumerate(scaled) if p < 1.0]
        large = [i for i, p in enumerate(scaled) if p >= 1.0]
        while small and large:
            l = small.pop()
            g = large.pop()
            self.prob[l] = scaled[l]
            self.alias[l] = g
            scaled[g] = (scaled[g] + scaled[l]) - 1.0
            if scaled[g] < 1.0:
                small.append(g)
            else:
                large.append(g)
        for g in large:
            self.prob[g] = 1.0
        for l in small:
            self.prob[l] = 1.0

    def sample_batch(self, m: int, rng: random.Random) -> Dict[K, int]:
        counts: Dict[K, int] = {}
        n = self.n
        prob = self.prob
        alias = self.alias
        items = self.items
        for _ in range(m):
            i = int(rng.random() * n)
            idx = i if rng.random() < prob[i] else alias[i]
            k = items[idx][0]
            counts[k] = counts.get(k, 0) + 1
        return counts
