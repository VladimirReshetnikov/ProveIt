"""RefreshTree: persistent labelled iid sample pools with sparse refresh.

The deterministic state comprises an AVL index on (coordinate, slot), a
persistent array on slot identifiers, and a persistent distribution root.
No operation in refresh scans the pool. Old occurrence ranks are always read
from the immutable input AVL, even while replacement coordinates are added
to the new AVL.

The probability contract is conditional: before refresh, the slot values
must have joint law P**M conditional on the selected source/target pair.
Selecting a target after inspecting those values need not satisfy it.
``from_values`` checks structural support only, not a distributional law.

All rational operations are exact. Random-bit and integer-arithmetic costs
belong to the chosen bounded-geometric and Bernoulli implementations.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import random
from typing import Callable, Iterable, Optional

from ratio_bridge import RatioBridge, Stats as RatioStats, Version


@dataclass
class Stats(RatioStats):
    """Structural work plus optional counters used by exact random helpers."""

    avl_visits: int = 0
    avl_allocations: int = 0
    slot_visits: int = 0
    slot_allocations: int = 0
    deficient_runs: int = 0
    occupied_deficient_runs: int = 0
    rejected_slots: int = 0
    gap_calls: int = 0
    geometric_calls: int = 0
    random_bits: int = 0
    precision_rounds: int = 0
    survival_tests: int = 0
    power_multiplications: int = 0
    max_working_precision: int = 0


Key = tuple[int, int]


@dataclass(frozen=True, slots=True, eq=False)
class _Occurrence:
    key: Key
    left: Optional["_Occurrence"]
    right: Optional["_Occurrence"]
    height: int
    size: int


def _height(node: Optional[_Occurrence]) -> int:
    return 0 if node is None else node.height


def _size(node: Optional[_Occurrence]) -> int:
    return 0 if node is None else node.size


def _occ(key: Key, left: Optional[_Occurrence], right: Optional[_Occurrence],
         stats: Optional[Stats]) -> _Occurrence:
    if stats is not None:
        stats.avl_allocations += 1
    return _Occurrence(key, left, right, 1 + max(_height(left), _height(right)),
                       1 + _size(left) + _size(right))


def _balanced(key: Key, left: Optional[_Occurrence],
              right: Optional[_Occurrence], stats: Optional[Stats]) -> _Occurrence:
    """Rebalance one path-copied AVL node without modifying either child."""
    balance = _height(left) - _height(right)
    if balance > 1:
        assert left is not None
        if _height(left.left) >= _height(left.right):
            return _occ(left.key, left.left,
                        _occ(key, left.right, right, stats), stats)
        middle = left.right
        assert middle is not None
        return _occ(middle.key,
                    _occ(left.key, left.left, middle.left, stats),
                    _occ(key, middle.right, right, stats), stats)
    if balance < -1:
        assert right is not None
        if _height(right.right) >= _height(right.left):
            return _occ(right.key, _occ(key, left, right.left, stats),
                        right.right, stats)
        middle = right.left
        assert middle is not None
        return _occ(middle.key, _occ(key, left, middle.left, stats),
                    _occ(right.key, middle.right, right.right, stats), stats)
    return _occ(key, left, right, stats)


def _insert(node: Optional[_Occurrence], key: Key,
            stats: Optional[Stats]) -> _Occurrence:
    if node is None:
        return _occ(key, None, None, stats)
    if stats is not None:
        stats.avl_visits += 1
    if key < node.key:
        return _balanced(node.key, _insert(node.left, key, stats), node.right, stats)
    if key > node.key:
        return _balanced(node.key, node.left, _insert(node.right, key, stats), stats)
    raise KeyError("Duplicate (coordinate, slot) occurrence")


def _pop_min(node: _Occurrence, stats: Optional[Stats]):
    if stats is not None:
        stats.avl_visits += 1
    if node.left is None:
        return node.key, node.right
    key, child = _pop_min(node.left, stats)
    return key, _balanced(node.key, child, node.right, stats)


def _delete(node: Optional[_Occurrence], key: Key,
            stats: Optional[Stats]) -> Optional[_Occurrence]:
    if node is None:
        raise KeyError("Missing (coordinate, slot) occurrence")
    if stats is not None:
        stats.avl_visits += 1
    if key < node.key:
        return _balanced(node.key, _delete(node.left, key, stats), node.right, stats)
    if key > node.key:
        return _balanced(node.key, node.left, _delete(node.right, key, stats), stats)
    if node.left is None:
        return node.right
    if node.right is None:
        return node.left
    successor, child = _pop_min(node.right, stats)
    return _balanced(successor, node.left, child, stats)


def _rank(node: Optional[_Occurrence], key: Key,
          stats: Optional[Stats]) -> int:
    """Number of keys strictly less than key."""
    answer = 0
    while node is not None:
        if stats is not None:
            stats.avl_visits += 1
        if key <= node.key:
            node = node.left
        else:
            answer += 1 + _size(node.left)
            node = node.right
    return answer


def _select(node: Optional[_Occurrence], rank: int,
            stats: Optional[Stats]) -> Key:
    if not 0 <= rank < _size(node):
        raise IndexError("Occurrence rank outside pool")
    while node is not None:
        if stats is not None:
            stats.avl_visits += 1
        count = _size(node.left)
        if rank < count:
            node = node.left
        elif rank == count:
            return node.key
        else:
            rank -= count + 1
            node = node.right
    raise AssertionError("Corrupt occurrence counts")


def _build_occurrences(keys: list[Key], lo: int, hi: int,
                       stats: Optional[Stats]) -> Optional[_Occurrence]:
    if lo == hi:
        return None
    mid = (lo + hi) // 2
    return _occ(keys[mid], _build_occurrences(keys, lo, mid, stats),
                _build_occurrences(keys, mid + 1, hi, stats), stats)


@dataclass(frozen=True, slots=True, eq=False)
class _Slot:
    value: Optional[int]
    left: Optional["_Slot"] = None
    right: Optional["_Slot"] = None


def _slot(value, left, right, stats: Optional[Stats]) -> _Slot:
    if stats is not None:
        stats.slot_allocations += 1
    return _Slot(value, left, right)


def _build_slots(values: list[int], lo: int, hi: int,
                 stats: Optional[Stats]) -> Optional[_Slot]:
    if lo == hi:
        return None
    if hi - lo == 1:
        return _slot(values[lo], None, None, stats)
    mid = (lo + hi) // 2
    return _slot(None, _build_slots(values, lo, mid, stats),
                 _build_slots(values, mid, hi, stats), stats)


def _get_slot(node: _Slot, lo: int, hi: int, index: int,
              stats: Optional[Stats]) -> int:
    while hi - lo > 1:
        if stats is not None:
            stats.slot_visits += 1
        mid = (lo + hi) // 2
        if index < mid:
            node, hi = node.left, mid
        else:
            node, lo = node.right, mid
        assert node is not None
    if stats is not None:
        stats.slot_visits += 1
    assert node.value is not None
    return node.value


def _set_slot(node: _Slot, lo: int, hi: int, index: int, value: int,
              stats: Optional[Stats]) -> _Slot:
    if stats is not None:
        stats.slot_visits += 1
    if hi - lo == 1:
        return _slot(value, None, None, stats)
    mid = (lo + hi) // 2
    assert node.left is not None and node.right is not None
    if index < mid:
        return _slot(None, _set_slot(node.left, lo, mid, index, value, stats),
                     node.right, stats)
    return _slot(None, node.left,
                 _set_slot(node.right, mid, hi, index, value, stats), stats)


@dataclass(frozen=True, slots=True, eq=False)
class RefreshTree:
    """An immutable identified sample pool attached to a weight-tree version.

    Slot identifiers are the integers 0..size-1 and remain unchanged across
    refreshes and forks. Use the class constructors rather than constructing
    the internal roots directly.
    """

    distribution: Version
    _occurrences: Optional[_Occurrence]
    _slots: Optional[_Slot]
    size: int

    @classmethod
    def from_values(cls, distribution: Version, values: Iterable[int], *,
                    validate: bool = True, stats: Optional[Stats] = None):
        """Index explicit values; support checks do not certify an iid law.

        Sorting takes O(M log(M+1)) comparisons; initial live storage is O(M).
        When validate=False the caller certifies positive source support.
        Coordinate bounds are checked in either case.
        """
        if distribution.total <= 0:
            raise ValueError("A sample pool needs positive total source mass")
        values = list(values)
        for value in values:
            if isinstance(value, bool) or not isinstance(value, int):
                raise TypeError("Sample coordinates must be integers")
            if not 0 <= value < distribution.n:
                raise ValueError("Sample coordinate outside source universe")
            if validate and distribution.weight(value, stats) <= 0:
                raise ValueError("Sample coordinate has zero source mass")
        keys = sorted((coordinate, slot) for slot, coordinate in enumerate(values))
        count = len(values)
        return cls(distribution, _build_occurrences(keys, 0, count, stats),
                   _build_slots(values, 0, count, stats), count)

    @classmethod
    def from_distribution(cls, distribution: Version, size: int, rng=None, *,
                          stats: Optional[Stats] = None):
        """Construct M fresh independent samples and their two indexes."""
        if isinstance(size, bool) or not isinstance(size, int):
            raise TypeError("Pool size must be an integer")
        if size < 0:
            raise ValueError("Pool size must be nonnegative")
        if distribution.total <= 0:
            raise ValueError("A sample pool needs positive total source mass")
        generator = random if rng is None else rng
        values = [distribution.sample(generator, stats) for _ in range(size)]
        return cls.from_values(distribution, values, validate=False, stats=stats)

    def fork(self):
        """A constant-time snapshot; immutable roots are shared."""
        return self

    def get(self, slot: int, stats: Optional[Stats] = None) -> int:
        if isinstance(slot, bool) or not isinstance(slot, int):
            raise TypeError("Slot must be an integer")
        if not 0 <= slot < self.size:
            raise IndexError("Slot outside pool")
        assert self._slots is not None
        return _get_slot(self._slots, 0, self.size, slot, stats)

    def to_list(self) -> list[int]:
        """Explicit O(M) materialization, separate from sparse refresh."""
        values = []

        def visit(node):
            if node is None:
                return
            if node.value is not None:
                values.append(node.value)
            else:
                visit(node.left)
                visit(node.right)

        visit(self._slots)
        return values

    def refresh(self, target: Version, rng=None, *, stats: Optional[Stats] = None,
                gap_sampler: Optional[Callable] = None):
        """Return (new immutable pool, [(slot, old, new), ...]).

        A gap sampler takes (rejection_probability, remaining, rng, stats)
        and returns the first Bernoulli success position in 1..remaining,
        or remaining+1 when there is no success. Independent calls are
        required. The default helper uses exact random-bit decisions.

        Every old deficient occurrence is independently rejected with
        1-q_i/p_i. Rejected slots draw independently from (Q-P)+/TV(P,Q).
        The selected target must preserve the conditional iid precondition
        described in the module docstring. Arbitrary realized input arrays
        still have well-defined transition semantics, but are not certified
        to turn into iid target samples.
        """
        if self.distribution.n != target.n or self.distribution.capacity != target.capacity:
            raise ValueError("Source and target universes must agree")
        if target.total <= 0:
            raise ValueError("Target distribution must have positive total mass")
        if self.size == 0:
            return RefreshTree(target, None, None, 0), []
        bridge = RatioBridge(self.distribution, target, stats)
        if bridge.tv == 0:
            return RefreshTree(target, self._occurrences, self._slots, self.size), []
        if gap_sampler is None:
            from series_random import bounded_geometric
            gap_sampler = bounded_geometric
        generator = random if rng is None else rng
        old_occurrences = self._occurrences
        occurrences, slots = old_occurrences, self._slots
        assert old_occurrences is not None and slots is not None
        changes = []

        for run in bridge.runs:
            if run.p_mass <= run.q_mass:
                continue
            if stats is not None:
                stats.deficient_runs += 1
            first = _rank(old_occurrences, (run.lo, -1), stats)
            stop = _rank(old_occurrences, (run.hi, -1), stats)
            count = stop - first
            if count == 0:
                continue
            if stats is not None:
                stats.occupied_deficient_runs += 1
            probability = 1 - run.q_mass / run.p_mass
            cursor = 0
            while cursor < count:
                remaining = count - cursor
                if probability == 1:
                    step = 1
                else:
                    if stats is not None:
                        stats.gap_calls += 1
                    step = gap_sampler(probability, remaining, generator, stats)
                    if (isinstance(step, bool) or not isinstance(step, int)
                            or not 1 <= step <= remaining + 1):
                        raise ValueError("Gap sampler violated its first-success contract")
                if step > remaining:
                    break
                old_coordinate, slot = _select(old_occurrences,
                                                first + cursor + step - 1, stats)
                cursor += step
                new_coordinate = bridge.sample_q_residual(generator, stats)
                # Residual supports are disjoint: every rejection is a change.
                assert new_coordinate != old_coordinate
                occurrences = _delete(occurrences, (old_coordinate, slot), stats)
                occurrences = _insert(occurrences, (new_coordinate, slot), stats)
                slots = _set_slot(slots, 0, self.size, slot, new_coordinate, stats)
                changes.append((slot, old_coordinate, new_coordinate))
                if stats is not None:
                    stats.rejected_slots += 1
        return RefreshTree(target, occurrences, slots, self.size), changes

    def audit(self) -> dict[str, int]:
        """Expensive O(M log n) support and index audit for tests only."""
        keys = []

        def visit(node, lower=None, upper=None):
            if node is None:
                return 0, 0
            if lower is not None:
                assert lower < node.key
            if upper is not None:
                assert node.key < upper
            lh, ls = visit(node.left, lower, node.key)
            keys.append(node.key)
            rh, rs = visit(node.right, node.key, upper)
            assert abs(lh - rh) <= 1
            assert node.height == 1 + max(lh, rh)
            assert node.size == 1 + ls + rs
            return node.height, node.size

        height, size = visit(self._occurrences)
        values = self.to_list()
        assert size == self.size == len(values)
        assert keys == sorted((coordinate, slot) for slot, coordinate in enumerate(values))
        for value in values:
            assert 0 <= value < self.distribution.n
            assert self.distribution.weight(value) > 0
        if self.size == 0:
            assert self._occurrences is None and self._slots is None
        return {"size": size, "height": height}


SamplePool = RefreshTree
