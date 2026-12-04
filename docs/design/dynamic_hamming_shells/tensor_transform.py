"""Six-bit rank-one correction for the binary Hamming distance kernel.

The sparse map stores numbered intermediate gates. A radix-65 digit is zero
for a rank-one block and encodes a binary word plus one for a residual block.
"""

from copy import copy
from functools import lru_cache
from itertools import combinations, product
from math import prod


@lru_cache(maxsize=None)
def _seed(node):
    words = range(64)
    rank_one = tuple(node ** (1 + x.bit_count() % 2) for x in words)
    residual = []
    for x in words:
        neighbors = []
        for y in words:
            value = node ** ((x ^ y).bit_count()) - rank_one[x] * rank_one[y]
            if value:
                neighbors.append((y + 1, value))
        residual.append(tuple(neighbors))
    # The six-bit residual is symmetric, so these are row and column lists.
    return rank_one, tuple(residual)


@lru_cache(maxsize=None)
def _plans(blocks):
    plans = []
    for count in range(blocks + 1):
        for index, residual in enumerate(combinations(range(blocks), count)):
            rank_one = tuple(i for i in range(blocks) if i not in residual)
            # Alternate the heavier half among odd-cardinality subsets.
            split = count // 2 + (count % 2) * (index % 2)
            plans.append((rank_one, residual[:split], residual[split:]))
    return tuple(plans)


_MISSING = object()


class _Node:
    __slots__ = ("children", "value")

    def __init__(self):
        self.children = [None, None]
        self.value = _MISSING


class GateTrie:
    """A sparse array with deterministic O(log(address_count) + 1) operations."""

    def __init__(self, address_count):
        if address_count < 1:
            raise ValueError("address space must contain at least one gate")
        self.address_count = address_count
        self.depth = (address_count - 1).bit_length()
        self.root = _Node()
        self.count = 0

    def __len__(self):
        return self.count

    def _bits(self, key):
        for shift in range(self.depth - 1, -1, -1):
            yield (key >> shift) & 1

    def get(self, key, default=None):
        if not 0 <= key < self.address_count:
            return default
        node = self.root
        for bit in self._bits(key):
            node = node.children[bit]
            if node is None:
                return default
        return default if node.value is _MISSING else node.value

    def __setitem__(self, key, value):
        if not 0 <= key < self.address_count:
            raise KeyError(key)
        node = self.root
        for bit in self._bits(key):
            if node.children[bit] is None:
                node.children[bit] = _Node()
            node = node.children[bit]
        if node.value is _MISSING:
            self.count += 1
        node.value = value

    def pop(self, key, default=_MISSING):
        node = self.root
        path = []
        if 0 <= key < self.address_count:
            for bit in self._bits(key):
                path.append((node, bit))
                node = node.children[bit]
                if node is None:
                    break
            if node is not None and node.value is not _MISSING:
                value = node.value
                node.value = _MISSING
                self.count -= 1
                for parent, bit in reversed(path):
                    parent.children[bit] = None
                    if parent.children[1 - bit] is not None:
                        break
                return value
        if default is _MISSING:
            raise KeyError(key)
        return default

    def popitem(self):
        if not self.count:
            raise KeyError("empty gate trie")
        node = self.root
        key = 0
        for _ in range(self.depth):
            bit = int(node.children[0] is None)
            key = 2 * key + bit
            node = node.children[bit]
        return key, self.pop(key)


class TensorDistanceTransform:
    """Point increments and coefficient reads for z**Hamming(y,x)."""

    def __init__(self, dimension, node):
        self.blocks = (dimension + 5) // 6
        self.plans = _plans(self.blocks)
        self.places = tuple(65 ** i for i in range(self.blocks))
        self.rank_one, self.residual = _seed(node)
        self.middle = GateTrie(65 ** self.blocks)
        self.max_update_gates = sum(29 ** len(left) for _, left, _ in self.plans)
        self.max_query_gates = sum(29 ** len(right) for _, _, right in self.plans)

    def empty_copy(self):
        transform = copy(self)
        transform.middle = GateTrie(self.middle.address_count)
        return transform

    def _terms(self, vertex, on_input):
        digits = tuple((vertex >> (6 * i)) & 63 for i in range(self.blocks))
        for rank_one, input_side, output_side in self.plans:
            scale = prod(self.rank_one[digits[i]] for i in rank_one)
            if not scale:
                continue
            vary, fixed = ((input_side, output_side) if on_input
                           else (output_side, input_side))
            base = sum((digits[i] + 1) * self.places[i] for i in fixed)
            choices = [self.residual[digits[i]] for i in vary]
            for neighbors in product(*choices):
                gate = base
                weight = scale
                for i, (symbol, coefficient) in zip(vary, neighbors):
                    gate += symbol * self.places[i]
                    weight *= coefficient
                yield gate, weight

    def add(self, center, change):
        for gate, coefficient in self._terms(center, on_input=True):
            value = self.middle.get(gate, 0) + coefficient * change
            if value:
                self.middle[gate] = value
            else:
                self.middle.pop(gate, None)

    def read(self, center):
        return sum(self.middle.get(gate, 0) * coefficient for gate, coefficient
                   in self._terms(center, on_input=False))
