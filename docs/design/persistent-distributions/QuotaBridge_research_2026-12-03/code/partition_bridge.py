"""Exact fixed-quota repair after rescaling one fixed bipartition.

Every population is split once into A and B.  Each side has its own
immutable quota index.  Positive uniform scale factors affect only the
root split law; conditional on J=|sample intersect A|, the within-side laws
do not change.  Compiling a bridge for one quota costs O(k+1) arithmetic.
This module does not implement arbitrary intervals or point-weight repair.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from math import gcd, lcm
from random import Random
from typing import Iterator, Sequence

from quota_bridge import (
    Rational,
    ResizeStats,
    SampleHandle,
    SampleNode,
    WeightIndex,
    build,
    count,
    enumerate_ids,
    resize,
    sample,
    validate_sample,
)


def _positive(value: Rational) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError("scale factors must be positive integers or Fraction values")
    value = Fraction(value)
    if value <= 0:
        raise ValueError("scale factors must be strictly positive")
    return value


@dataclass(frozen=True, slots=True)
class PartitionIndex:
    left: WeightIndex
    right: WeightIndex
    max_quota: int
    left_scale: Fraction = Fraction(1)
    right_scale: Fraction = Fraction(1)

    @property
    def size(self) -> int:
        return self.left.size + self.right.size


@dataclass(frozen=True, slots=True)
class PartitionSample:
    index: PartitionIndex
    root: SampleNode | None

    @property
    def count(self) -> int:
        return count(self.root)


@dataclass(frozen=True, slots=True)
class IntegerLaw:
    support: tuple[int, ...]
    masses: tuple[int, ...]
    cumulative: tuple[int, ...]

    @property
    def total(self) -> int:
        return 0 if not self.cumulative else self.cumulative[-1]


@dataclass(slots=True)
class RepairStats:
    acceptance_draws: int = 0
    residual_draws: int = 0
    residual_comparisons: int = 0
    accepted: int = 0
    root_allocations: int = 0
    subtree: ResizeStats = field(default_factory=ResizeStats)


@dataclass(frozen=True, slots=True)
class RepairResult:
    sample: PartitionSample
    added: tuple[int, ...]
    removed: tuple[int, ...]
    unchanged: bool
    stats: RepairStats

    @property
    def replacements(self) -> int:
        return len(self.added)


def _law(weighted_atoms: Sequence[tuple[int, Fraction]]) -> IntegerLaw:
    atoms = [(j, mass) for j, mass in weighted_atoms if mass > 0]
    if not atoms:
        return IntegerLaw((), (), ())
    denominator = 1
    for _, mass in atoms:
        denominator = lcm(denominator, mass.denominator)
    integral = [mass.numerator * (denominator // mass.denominator) for _, mass in atoms]
    common = 0
    for mass in integral:
        common = gcd(common, mass)
    integral = [mass // common for mass in integral]
    cumulative: list[int] = []
    total = 0
    for mass in integral:
        total += mass
        cumulative.append(total)
    return IntegerLaw(tuple(j for j, _ in atoms), tuple(integral), tuple(cumulative))


def build_partition(
    left_weights: Sequence[Rational],
    right_weights: Sequence[Rational],
    max_quota: int | None = None,
) -> PartitionIndex:
    n = len(left_weights) + len(right_weights)
    if max_quota is not None and (isinstance(max_quota, bool) or not isinstance(max_quota, int)):
        raise TypeError("max_quota must be an integer")
    cap = n if max_quota is None else min(n, max_quota)
    if cap < 0:
        raise ValueError("max_quota must be nonnegative")
    return PartitionIndex(build(left_weights, cap), build(right_weights, cap), cap)


def rescale(
    index: PartitionIndex,
    *,
    left_factor: Rational = 1,
    right_factor: Rational = 1,
) -> PartitionIndex:
    """Create scale metadata in O(1); bridge compilation is a separate O(k+1) step."""
    a = _positive(left_factor)
    b = _positive(right_factor)
    if a == 1 and b == 1:
        return index
    return PartitionIndex(index.left, index.right, index.max_quota, index.left_scale * a, index.right_scale * b)


def _check_quota(index: PartitionIndex, quota: int) -> None:
    if isinstance(quota, bool) or not isinstance(quota, int):
        raise TypeError("quota must be an integer")
    if not 0 <= quota <= index.max_quota:
        raise ValueError(f"quota must lie in [0, {index.max_quota}]")


def split_law(index: PartitionIndex, quota: int) -> IntegerLaw:
    """Return the exact law of the number of selected identifiers in A."""
    _check_quota(index, quota)
    left_powers = [Fraction(1)]
    right_powers = [Fraction(1)]
    for _ in range(quota):
        left_powers.append(left_powers[-1] * index.left_scale)
        right_powers.append(right_powers[-1] * index.right_scale)
    atoms = [
        (
            j,
            index.left.coefficient(j)
            * index.right.coefficient(quota - j)
            * left_powers[j]
            * right_powers[quota - j],
        )
        for j in range(max(0, quota - index.right.size), min(quota, index.left.size) + 1)
    ]
    return _law(atoms)


def _draw(law: IntegerLaw, rng: Random, stats: RepairStats | None = None) -> int:
    if not law.support:
        raise ValueError("cannot draw from an empty residual law")
    if len(law.support) == 1:
        return law.support[0]
    value = rng.randrange(law.total)
    if stats is not None:
        stats.residual_draws += 1
    lo, hi = 0, len(law.support) - 1
    while lo < hi:
        middle = (lo + hi) // 2
        if stats is not None:
            stats.residual_comparisons += 1
        if law.cumulative[middle] > value:
            hi = middle
        else:
            lo = middle + 1
    return law.support[lo]


def sample_partition(index: PartitionIndex, quota: int, rng: Random | None = None) -> PartitionSample:
    """Draw a new sample.  Constructing its root split row costs O(quota)."""
    generator = Random() if rng is None else rng
    law = split_law(index, quota)
    j = _draw(law, generator)
    left = sample(index.left, j, generator)
    right = sample(index.right, quota - j, generator)
    root = None if quota == 0 else SampleNode(quota, left.root, right.root)
    return PartitionSample(index, root)


@dataclass(frozen=True, slots=True)
class PartitionBridge:
    source: PartitionIndex
    target: PartitionIndex
    quota: int
    source_law: IntegerLaw
    target_law: IntegerLaw
    # Ratios indexed by source_law.support's contiguous feasible interval.
    retention: tuple[Fraction, ...]
    residual: IntegerLaw
    total_variation: Fraction

    def repair(
        self,
        old: PartitionSample,
        rng: Random | None = None,
        *,
        stats: RepairStats | None = None,
    ) -> RepairResult:
        if not isinstance(old, PartitionSample) or old.index is not self.source:
            raise ValueError("sample is not bound to this bridge's source PartitionIndex")
        if old.count != self.quota:
            raise ValueError("sample quota differs from the compiled bridge quota")
        generator = Random() if rng is None else rng
        work = RepairStats() if stats is None else stats
        old_left = None if old.root is None else old.root.left
        old_right = None if old.root is None else old.root.right
        j = count(old_left)
        probability = self.retention[j - self.source_law.support[0]]
        accepted = probability == 1
        if not accepted:
            work.acceptance_draws += 1
            accepted = generator.randrange(probability.denominator) < probability.numerator
        if accepted:
            work.accepted += 1
            return RepairResult(PartitionSample(self.target, old.root), (), (), True, work)

        target_j = _draw(self.residual, generator, work)
        left_result = resize(
            self.source.left,
            SampleHandle(self.source.left, old_left),
            target_j,
            generator,
            stats=work.subtree,
        )
        right_result = resize(
            self.source.right,
            SampleHandle(self.source.right, old_right),
            self.quota - target_j,
            generator,
            stats=work.subtree,
        )
        offset = self.source.left.size
        added = left_result.added + tuple(offset + i for i in right_result.added)
        removed = left_result.removed + tuple(offset + i for i in right_result.removed)
        work.root_allocations += 1
        root = SampleNode(self.quota, left_result.root, right_result.root)
        return RepairResult(PartitionSample(self.target, root), added, removed, False, work)


def compile_bridge(source: PartitionIndex, target: PartitionIndex, quota: int) -> PartitionBridge:
    """Compile exact maximal root-count coupling for one fixed sample quota.

    The two side WeightIndex objects must be identical.  Only their uniform
    scale metadata may differ.  The bridge is reusable for any number of
    samples from source's fixed-quota law.
    """
    if source.left is not target.left or source.right is not target.right:
        raise ValueError("partition repair only supports uniform rescaling of the same two side indexes")
    _check_quota(source, quota)
    _check_quota(target, quota)
    p = split_law(source, quota)
    q = split_law(target, quota)
    if p.support != q.support:
        raise AssertionError("positive rescaling changed feasible support")
    retention: list[Fraction] = []
    residual_atoms: list[tuple[int, Fraction]] = []
    total_variation = Fraction(0)
    for j, p_mass, q_mass in zip(p.support, p.masses, q.masses):
        old = Fraction(p_mass, p.total)
        new = Fraction(q_mass, q.total)
        retention.append(min(Fraction(1), new / old))
        excess = max(Fraction(0), new - old)
        if excess:
            residual_atoms.append((j, excess))
            total_variation += excess
    return PartitionBridge(source, target, quota, p, q, tuple(retention), _law(residual_atoms), total_variation)


def enumerate_partition(selected: PartitionSample) -> Iterator[int]:
    index = selected.index
    left = None if selected.root is None else selected.root.left
    right = None if selected.root is None else selected.root.right
    yield from enumerate_ids(index.left, SampleHandle(index.left, left))
    for identifier in enumerate_ids(index.right, SampleHandle(index.right, right)):
        yield index.left.size + identifier


def validate_partition_sample(selected: PartitionSample) -> None:
    index = selected.index
    if selected.root is None:
        return
    if count(selected.root.left) + count(selected.root.right) != selected.count:
        raise AssertionError("partition sample count mismatch")
    _check_quota(index, selected.count)
    validate_sample(index.left, SampleHandle(index.left, selected.root.left))
    validate_sample(index.right, SampleHandle(index.right, selected.root.right))


if __name__ == "__main__":
    generator = Random(20261203)
    old_index = build_partition([1, 2, 4, 8], [3, 5, 7, 11], 5)
    new_index = rescale(old_index, left_factor=4)
    bridge = compile_bridge(old_index, new_index, 5)
    old = sample_partition(old_index, 5, generator)
    repaired = bridge.repair(old, generator)
    print("old:", list(enumerate_partition(old)))
    print("new:", list(enumerate_partition(repaired.sample)))
    print("added:", repaired.added, "removed:", repaired.removed)
    print("total variation:", bridge.total_variation)
