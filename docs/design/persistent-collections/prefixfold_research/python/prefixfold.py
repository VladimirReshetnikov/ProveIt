"""PrefixFold: executable specification of the prefix-XOR monoid variant.

All published versions are immutable. The manager owns an append-only trie arena.
Python integers support arbitrary widths for correctness, but the paper's O(1)
tag/comparison primitive cost applies only when the width fits a RAM word.
The C++ implementation supplies the packed arbitrary-width zero-suffix variant.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Iterator


@dataclass(frozen=True, slots=True)
class _Profile:
    depth: int
    multiplicity: int
    left: _Profile | None
    right: _Profile | None
    height: int
    total: int
    distinct: int
    minimum: int
    maximum: int


def _height(t: _Profile | None) -> int:
    return t.height if t else 0


def _total(t: _Profile | None) -> int:
    return t.total if t else 0


@dataclass(frozen=True, slots=True)
class _Handle:
    node: int
    keep: int
    xor: int = 0


@dataclass(frozen=True, slots=True)
class _Node:
    representative: int
    split: int = -1
    left: _Handle | None = None
    right: _Handle | None = None


@dataclass(slots=True)
class Counters:
    trie_exposures: int = 0
    trie_allocations: int = 0
    profile_visits: int = 0
    profile_allocations: int = 0
    tag_compositions: int = 0
    key_comparisons: int = 0


class PrefixFold:
    """Manager for fixed-width bitvector sets; coordinates are MSB first."""

    def __init__(self, width: int):
        if not isinstance(width, int) or isinstance(width, bool) or width < 1:
            raise ValueError("width must be a positive integer")
        self.width = width
        self.full_mask = (1 << width) - 1
        self._nodes: list[_Node | None] = [None]
        self.counters = Counters()

    def reset_counters(self) -> None:
        self.counters = Counters()

    @property
    def empty(self) -> Version:
        return Version(self, None, None)

    def _key(self, value: int) -> None:
        if not isinstance(value, int) or isinstance(value, bool) or not 0 <= value <= self.full_mask:
            raise ValueError("key or XOR constant is outside the bitvector universe")

    def _cut(self, keep: int) -> None:
        if not isinstance(keep, int) or isinstance(keep, bool) or not 0 <= keep <= self.width:
            raise ValueError("prefix length must be between zero and width")

    def mask(self, keep: int) -> int:
        return self.full_mask ^ ((1 << (self.width - keep)) - 1)

    def _bit(self, value: int, depth: int) -> int:
        return (value >> (self.width - 1 - depth)) & 1

    def _apply(self, handle: _Handle, value: int) -> int:
        return (value & self.mask(handle.keep)) ^ handle.xor

    def _act(self, inner: _Handle, keep: int, constant: int) -> _Handle:
        if keep == self.width and constant == 0:
            return inner
        self.counters.tag_compositions += 1
        return _Handle(inner.node, min(inner.keep, keep),
                       (inner.xor & self.mask(keep)) ^ constant)

    def _rep(self, handle: _Handle) -> int:
        n = self._nodes[handle.node]
        assert n is not None
        return self._apply(handle, n.representative)

    def _leaf(self, key: int) -> _Handle:
        self._nodes.append(_Node(key))
        self.counters.trie_allocations += 1
        return _Handle(len(self._nodes) - 1, self.width)

    def _branch(self, split: int, left: _Handle, right: _Handle) -> _Handle:
        self._nodes.append(_Node(self._rep(left), split, left, right))
        self.counters.trie_allocations += 1
        return _Handle(len(self._nodes) - 1, self.width)

    def _expose(self, handle: _Handle) -> tuple[int, int, _Handle | None, _Handle | None]:
        self.counters.trie_exposures += 1
        n = self._nodes[handle.node]
        assert n is not None
        rep = self._apply(handle, n.representative)
        if n.split < 0 or n.split >= handle.keep:
            return -1, rep, None, None
        assert n.left is not None and n.right is not None
        left = self._act(n.left, handle.keep, handle.xor)
        right = self._act(n.right, handle.keep, handle.xor)
        if self._bit(handle.xor, n.split):
            left, right = right, left
        return n.split, rep, left, right

    def _search(self, root: _Handle, key: int):
        path = []
        cur = root
        while True:
            split, rep, left, right = self._expose(cur)
            if split < 0:
                return cur, rep, path
            assert left is not None and right is not None
            direction = self._bit(key, split)
            path.append((cur, split, left, right, direction))
            cur = right if direction else left

    def _profile_node(self, depth: int, count: int, left: _Profile | None,
                      right: _Profile | None) -> _Profile:
        self.counters.profile_allocations += 1
        return _Profile(depth, count, left, right, 1 + max(_height(left), _height(right)),
                        count + _total(left) + _total(right),
                        1 + (left.distinct if left else 0) + (right.distinct if right else 0),
                        left.minimum if left else depth, right.maximum if right else depth)

    def _balance(self, depth: int, count: int, left: _Profile | None,
                 right: _Profile | None) -> _Profile:
        if _height(left) > _height(right) + 1:
            assert left is not None
            if _height(left.left) >= _height(left.right):
                return self._profile_node(left.depth, left.multiplicity, left.left,
                    self._profile_node(depth, count, left.right, right))
            pivot = left.right
            assert pivot is not None
            return self._profile_node(pivot.depth, pivot.multiplicity,
                self._profile_node(left.depth, left.multiplicity, left.left, pivot.left),
                self._profile_node(depth, count, pivot.right, right))
        if _height(right) > _height(left) + 1:
            assert right is not None
            if _height(right.right) >= _height(right.left):
                return self._profile_node(right.depth, right.multiplicity,
                    self._profile_node(depth, count, left, right.left), right.right)
            pivot = right.left
            assert pivot is not None
            return self._profile_node(pivot.depth, pivot.multiplicity,
                self._profile_node(depth, count, left, pivot.left),
                self._profile_node(right.depth, right.multiplicity, pivot.right, right.right))
        return self._profile_node(depth, count, left, right)

    def _join(self, left: _Profile | None, depth: int, count: int,
              right: _Profile | None) -> _Profile:
        self.counters.profile_visits += 1
        if _height(left) > _height(right) + 1:
            assert left is not None
            return self._balance(left.depth, left.multiplicity, left.left,
                                  self._join(left.right, depth, count, right))
        if _height(right) > _height(left) + 1:
            assert right is not None
            return self._balance(right.depth, right.multiplicity,
                                  self._join(left, depth, count, right.left), right.right)
        return self._profile_node(depth, count, left, right)

    def _pop_min(self, t: _Profile) -> tuple[int, int, _Profile | None]:
        self.counters.profile_visits += 1
        if t.left is None:
            return t.depth, t.multiplicity, t.right
        depth, count, rest = self._pop_min(t.left)
        return depth, count, self._balance(t.depth, t.multiplicity, rest, t.right)

    def _change(self, t: _Profile | None, depth: int, delta: int) -> _Profile | None:
        self.counters.profile_visits += 1
        if t is None:
            if delta <= 0:
                raise AssertionError("missing profile depth")
            return self._profile_node(depth, delta, None, None)
        if depth < t.depth:
            return self._balance(t.depth, t.multiplicity, self._change(t.left, depth, delta), t.right)
        if depth > t.depth:
            return self._balance(t.depth, t.multiplicity, t.left, self._change(t.right, depth, delta))
        count = t.multiplicity + delta
        if count < 0:
            raise AssertionError("negative profile multiplicity")
        if count:
            return self._profile_node(depth, count, t.left, t.right)
        if t.left is None:
            return t.right
        if t.right is None:
            return t.left
        key, multiplicity, rest = self._pop_min(t.right)
        return self._balance(key, multiplicity, t.left, rest)

    def _take_less(self, t: _Profile | None, cutoff: int) -> _Profile | None:
        self.counters.profile_visits += 1
        if t is None or t.maximum < cutoff:
            return t
        if t.minimum >= cutoff:
            return None
        if t.depth >= cutoff:
            return self._take_less(t.left, cutoff)
        return self._join(t.left, t.depth, t.multiplicity, self._take_less(t.right, cutoff))

    def _prefix_total(self, t: _Profile | None, cutoff: int) -> int:
        total = 0
        while t:
            self.counters.profile_visits += 1
            if t.depth < cutoff:
                total += _total(t.left) + t.multiplicity
                t = t.right
            else:
                t = t.left
        return total

    def _select_depth(self, t: _Profile, rank: int) -> int:
        while True:
            self.counters.profile_visits += 1
            before = _total(t.left)
            if rank < before:
                assert t.left is not None
                t = t.left
            elif rank < before + t.multiplicity:
                return t.depth
            else:
                rank -= before + t.multiplicity
                assert t.right is not None
                t = t.right

    def _add(self, version: Version, key: int) -> Version:
        if version.root is None:
            return Version(self, self._leaf(key), None)
        leaf, rep, path = self._search(version.root, key)
        self.counters.key_comparisons += 1
        difference = rep ^ key
        if difference == 0:
            return version
        split = self.width - difference.bit_length()
        index = 0
        while index < len(path) and path[index][1] < split:
            index += 1
        subtree = path[index][0] if index < len(path) else leaf
        fresh = self._leaf(key)
        result = self._branch(split, subtree, fresh) if self._bit(key, split) else self._branch(split, fresh, subtree)
        for _, oldsplit, left, right, direction in reversed(path[:index]):
            result = self._branch(oldsplit, left, result) if direction else self._branch(oldsplit, result, right)
        return Version(self, result, self._change(version.profile, split, 1))

    def _discard(self, version: Version, key: int) -> Version:
        if version.root is None:
            return version
        _, rep, path = self._search(version.root, key)
        self.counters.key_comparisons += 1
        if rep != key:
            return version
        if not path:
            return self.empty
        _, removed_split, left, right, direction = path[-1]
        result = left if direction else right
        for _, split, left, right, direction in reversed(path[:-1]):
            result = self._branch(split, left, result) if direction else self._branch(split, result, right)
        return Version(self, result, self._change(version.profile, removed_split, -1))

    def _contains(self, root: _Handle | None, key: int) -> bool:
        if root is None:
            return False
        current = root
        while True:
            split, rep, left, right = self._expose(current)
            if split < 0:
                self.counters.key_comparisons += 1
                return rep == key
            assert left is not None and right is not None
            current = right if self._bit(key, split) else left

    def _values(self, root: _Handle | None) -> Iterator[int]:
        stack = [root] if root else []
        while stack:
            current = stack.pop()
            split, rep, left, right = self._expose(current)
            if split < 0:
                yield rep
            else:
                assert left is not None and right is not None
                stack.append(right)
                stack.append(left)


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    manager: PrefixFold
    root: _Handle | None
    profile: _Profile | None

    @property
    def size(self) -> int:
        return 1 + _total(self.profile) if self.root else 0

    def __len__(self) -> int:
        return self.size

    def __contains__(self, key: int) -> bool:
        self.manager._key(key)
        return self.manager._contains(self.root, key)

    def values(self) -> Iterator[int]:
        return self.manager._values(self.root)

    def add(self, key: int) -> Version:
        self.manager._key(key)
        return self.manager._add(self, key)

    def discard(self, key: int) -> Version:
        self.manager._key(key)
        return self.manager._discard(self, key)

    def transform(self, keep: int, constant: int = 0) -> Version:
        self.manager._cut(keep)
        self.manager._key(constant)
        if self.root is None or (keep == self.manager.width and constant == 0):
            return self
        return Version(self.manager, self.manager._act(self.root, keep, constant),
                       self.manager._take_less(self.profile, keep))

    def round(self, keep: int) -> Version:
        return self.transform(keep)

    def xor(self, constant: int) -> Version:
        return self.transform(self.manager.width, constant)

    def prefix_count(self, keep: int) -> int:
        self.manager._cut(keep)
        return 1 + self.manager._prefix_total(self.profile, keep) if self.root else 0

    def prefix_for_count(self, target: int) -> int:
        if not 1 <= target <= self.size:
            raise ValueError("target must be between one and current cardinality")
        if target == 1:
            return 0
        assert self.profile is not None
        return self.manager._select_depth(self.profile, target - 2) + 1

    def coarsen_to_budget(self, budget: int) -> Version:
        """Use the finest prefix resolution with at most `budget` distinct keys.

        Prefix counts can jump, so the resulting size can be strictly less than
        the budget. Empty sets accept zero; a nonempty set cannot reach size zero.
        """
        if not isinstance(budget, int) or isinstance(budget, bool) or budget < 0:
            raise ValueError("budget must be a nonnegative integer")
        if self.size <= budget:
            return self
        if budget == 0:
            raise ValueError("a nonempty set cannot be coarsened to an empty set")
        assert self.profile is not None
        cutoff = self.manager._select_depth(self.profile, budget - 1)
        return self.round(cutoff)

    def view(self, keep: int, constant: int = 0) -> LazyView:
        self.manager._cut(keep)
        self.manager._key(constant)
        root = self.manager._act(self.root, keep, constant) if self.root else None
        return LazyView(self.manager, root, self.profile, keep)

    def union(self, other: Version) -> Version:
        """Simple correctness fallback; not a frontier-optimal set merge."""
        if other.manager is not self.manager:
            raise ValueError("versions must use the same manager")
        result, small = (self, other) if self.size >= other.size else (other, self)
        for key in small.values():
            result = result.add(key)
        return result

    def intersection(self, other: Version) -> Version:
        if other.manager is not self.manager:
            raise ValueError("versions must use the same manager")
        result = self.manager.empty
        small, large = (self, other) if self.size <= other.size else (other, self)
        for key in small.values():
            if key in large:
                result = result.add(key)
        return result

    def difference(self, other: Version) -> Version:
        if other.manager is not self.manager:
            raise ValueError("versions must use the same manager")
        result = self
        for key in other.values():
            result = result.discard(key)
        return result

    def symmetric_difference(self, other: Version) -> Version:
        if other.manager is not self.manager:
            raise ValueError("versions must use the same manager")
        result = self
        for key in other.values():
            result = result.discard(key) if key in result else result.add(key)
        return result


@dataclass(frozen=True, slots=True, eq=False)
class LazyView:
    """Constant-primitive-work construction; counts use one histogram rank query."""
    manager: PrefixFold
    root: _Handle | None
    base_profile: _Profile | None
    profile_cutoff: int

    @property
    def size(self) -> int:
        return 1 + self.manager._prefix_total(self.base_profile, self.profile_cutoff) if self.root else 0

    def values(self) -> Iterator[int]:
        return self.manager._values(self.root)

    def __contains__(self, key: int) -> bool:
        self.manager._key(key)
        return self.manager._contains(self.root, key)

    def prefix_count(self, keep: int) -> int:
        self.manager._cut(keep)
        return 1 + self.manager._prefix_total(self.base_profile, min(keep, self.profile_cutoff)) if self.root else 0

    def view(self, keep: int, constant: int = 0) -> LazyView:
        self.manager._cut(keep)
        self.manager._key(constant)
        root = self.manager._act(self.root, keep, constant) if self.root else None
        return LazyView(self.manager, root, self.base_profile, min(keep, self.profile_cutoff))

    def freeze(self) -> Version:
        return Version(self.manager, self.root,
                       self.manager._take_less(self.base_profile, self.profile_cutoff))

    def add(self, key: int) -> Version:
        return self.freeze().add(key)

    def discard(self, key: int) -> Version:
        return self.freeze().discard(key)
