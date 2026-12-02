"""Exact reference for the bounded-witness index.

This is a correctness demonstrator, NOT the fast data structure in the paper.
It replaces AF-F14 by direct O(D)-time scalar products and the efficient
universal selector by a small-instance bit-coordinate construction.  No
running-time experiment on this module validates the claimed asymptotic bound.

Labels are 1,...,D.  A query returns the exact envelope intersection size and
either ALL witnesses (size at most K) or an explicit overflow indication.
Numerical weights are entirely separate from the fixed support envelope.
"""

from collections import deque
from dataclasses import dataclass
from itertools import combinations, product
from math import inf
from typing import Any


def geometric_caps(cap: int) -> tuple[int, ...]:
    if cap < 1:
        raise ValueError("The witness cap must be positive")
    caps = []
    level = 1
    while level < cap:
        caps.append(level)
        level *= 2
    caps.append(cap)
    return tuple(caps)


def coordinate_selectors(dimension: int, cap: int) -> tuple[int, ...]:
    """Return a universal bounded-cap selector as integer subset masks.

    For a target x and at most cap-1 rivals, choose one differing binary
    coordinate per rival.  Fixing their union to x's bits isolates x.  We
    include every such coordinate-pattern mask.  The construction is intended
    for small inputs, not for the near-linear selector bound in the paper.
    """
    if dimension < 1 or not 1 <= cap <= dimension:
        raise ValueError("Require D >= 1 and 1 <= cap <= D")
    bits = max(1, (dimension - 1).bit_length())
    masks = set()
    for size in range(min(bits, cap - 1) + 1):
        for positions in combinations(range(bits), size):
            for pattern in product((0, 1), repeat=size):
                mask = 0
                for label0 in range(dimension):
                    if all((label0 >> bit) & 1 == value
                           for bit, value in zip(positions, pattern)):
                        mask |= 1 << label0
                if mask:
                    masks.add(mask)
    return tuple(sorted(masks))


@dataclass(frozen=True)
class QueryResult:
    cardinality: int
    witnesses: tuple[int, ...] | None

    @property
    def overflow(self) -> bool:
        return self.witnesses is None


class DenseReferenceOracle:
    """Two Boolean matrices represented by row/column support masks.

    Each scalar-product query literally scans D labels.  The weighted query
    has label r at coordinate r, hence computes the sum of witness labels.
    """

    def __init__(self, left: tuple[int, ...], right: tuple[int, ...], d: int):
        self.left = left
        self.right = right
        self.dimension = d
        self.calls = 0

    def query(self, row: int, col: int, mask: int, label_sum: bool = False) -> int:
        self.calls += 1
        answer = 0
        for label0 in range(self.dimension):
            bit = 1 << label0
            if self.left[row] & bit and self.right[col] & bit and mask & bit:
                answer += label0 + 1 if label_sum else 1
        return answer


class BoundedWitnessIndex:
    def __init__(self, left_masks, right_masks, dimension: int, cap: int):
        if dimension < 1 or not 1 <= cap <= dimension:
            raise ValueError("Require D >= 1 and 1 <= K <= D")
        self.dimension = dimension
        self.cap = cap
        self.full_mask = (1 << dimension) - 1
        self.left_masks = tuple(left_masks)
        self.right_masks = tuple(right_masks)
        if any(mask < 0 or mask > self.full_mask
               for mask in self.left_masks + self.right_masks):
            raise ValueError("Invalid envelope mask")
        self.oracle = DenseReferenceOracle(self.left_masks, self.right_masks, dimension)
        self.caps = geometric_caps(cap)
        self.families = {}
        self.occurrences = {}
        for level in self.caps:
            masks = coordinate_selectors(dimension, level)
            self.families[level] = masks
            self.occurrences[level] = tuple(
                tuple(index for index, mask in enumerate(masks) if mask & (1 << label0))
                for label0 in range(dimension)
            )
        self.statistics = {"queries": 0, "empty": 0, "overflow": 0,
                           "recovered": 0, "stale_queue_skips": 0,
                           "peeling_updates": 0, "weight_updates": 0}
        self.left_weights = [[int(bool(mask & (1 << label0)))
                              for label0 in range(dimension)]
                             for mask in self.left_masks]
        self.right_weights = [[int(bool(mask & (1 << label0)))
                               for mask in self.right_masks]
                              for label0 in range(dimension)]

    def query(self, row: int, col: int) -> QueryResult:
        if not 0 <= row < len(self.left_masks) or not 0 <= col < len(self.right_masks):
            raise IndexError("Matrix entry outside the index")
        self.statistics["queries"] += 1
        size = self.oracle.query(row, col, self.full_mask)
        if size > self.cap:
            self.statistics["overflow"] += 1
            return QueryResult(size, None)
        if size == 0:
            self.statistics["empty"] += 1
            return QueryResult(0, ())
        level = next(level for level in self.caps if level >= size)
        masks = self.families[level]
        counts = [self.oracle.query(row, col, mask) for mask in masks]
        sums = [self.oracle.query(row, col, mask, True) for mask in masks]
        queue = deque(index for index, count in enumerate(counts) if count == 1)
        recovered = set()
        while queue:
            index = queue.popleft()
            # Another singleton bucket may already have removed this element.
            if counts[index] != 1:
                self.statistics["stale_queue_skips"] += 1
                continue
            label = sums[index]
            if not 1 <= label <= self.dimension or label in recovered:
                raise AssertionError("Invalid or duplicate singleton witness")
            bit = 1 << (label - 1)
            if not self.left_masks[row] & self.right_masks[col] & bit:
                raise AssertionError("Reported label is not in the envelope")
            recovered.add(label)
            for touched in self.occurrences[level][label - 1]:
                if counts[touched] < 1:
                    raise AssertionError("Peeling violated its residual-set invariant")
                counts[touched] -= 1
                sums[touched] -= label
                self.statistics["peeling_updates"] += 1
                if counts[touched] == 1:
                    queue.append(touched)
        if len(recovered) != size:
            raise AssertionError("Selector failed to recover the complete intersection")
        if any(counts) or any(sums):
            raise AssertionError("Nonzero residual after complete recovery")
        self.statistics["recovered"] += size
        return QueryResult(size, tuple(sorted(recovered)))

    def update_left(self, row: int, label: int, value: Any) -> None:
        if not 1 <= label <= self.dimension:
            raise IndexError("Invalid label")
        if not self.left_masks[row] & (1 << (label - 1)):
            raise ValueError("An insertion outside the fixed envelope requires rebuilding")
        self.left_weights[row][label - 1] = value
        self.statistics["weight_updates"] += 1

    def update_right(self, label: int, col: int, value: Any) -> None:
        if not 1 <= label <= self.dimension:
            raise IndexError("Invalid label")
        if not self.right_masks[col] & (1 << (label - 1)):
            raise ValueError("An insertion outside the fixed envelope requires rebuilding")
        self.right_weights[label - 1][col] = value
        self.statistics["weight_updates"] += 1

    def aggregate(self, row: int, col: int, add, multiply, zero):
        result = self.query(row, col)
        if result.overflow:
            return result, None
        value = zero
        for label in result.witnesses:
            value = add(value, multiply(self.left_weights[row][label - 1],
                                       self.right_weights[label - 1][col]))
        return result, value

    def sum_product(self, row: int, col: int):
        return self.aggregate(row, col, lambda x, y: x + y,
                              lambda x, y: x * y, 0)

    def min_plus(self, row: int, col: int):
        return self.aggregate(row, col, min, lambda x, y: x + y, inf)
