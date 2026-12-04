"""Targeted exact arithmetic, boundary, persistence, and invariant checks.

Run: python3 -m unittest -v test_quota_bridge.py
No Monte Carlo goodness-of-fit assertion is used.  Probability checks are
exact rational identities; randomized tests check structural behavior.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod
from random import Random
import unittest

import quota_bridge as qb
import partition_bridge as pb


class FixedRandom:
    """Exercise a precise integer CDF boundary, including zero and last."""

    def __init__(self, value: int):
        self.value = value
        self.calls = 0

    def randrange(self, stop: int) -> int:
        if not 0 <= self.value < stop:
            raise AssertionError("fixed integer draw outside requested range")
        self.calls += 1
        return self.value


def subset_law(weights, quota):
    masses = {
        frozenset(chosen): prod((Fraction(weights[i]) for i in chosen), start=Fraction(1))
        for chosen in combinations(range(len(weights)), quota)
    }
    total = sum(masses.values(), Fraction(0))
    return {chosen: mass / total for chosen, mass in masses.items()}


def all_index_nodes(node):
    if node is None:
        return
    yield node
    if node.left is not None:
        yield from all_index_nodes(node.left)
        yield from all_index_nodes(node.right)


def check_pointer_sharing(test, index_node, old, new):
    if qb.count(old) == qb.count(new):
        test.assertIs(old, new)
        return
    if index_node.size == 1:
        return
    check_pointer_sharing(test, index_node.left, None if old is None else old.left, None if new is None else new.left)
    check_pointer_sharing(test, index_node.right, None if old is None else old.right, None if new is None else new.right)


class QuotaBridgeTests(unittest.TestCase):
    def test_coefficients_and_reweight_persistence(self):
        values = [Fraction(2, 3), 3, Fraction(5, 2), 7, 11, Fraction(13, 5)]
        for cap in range(len(values) + 1):
            index = qb.build(values, cap)
            qb.validate_index(index)
            for quota in range(cap + 1):
                expected = sum((prod((Fraction(values[i]) for i in selected), start=Fraction(1)) for selected in combinations(range(len(values)), quota)), Fraction(0))
                self.assertEqual(index.coefficient(quota), expected)
            changed_values = list(values)
            changed_values[1] = Fraction(17, 4)
            changed = qb.reweight(index, 1, changed_values[1])
            qb.validate_index(changed)
            self.assertEqual(qb.weights(index), tuple(map(Fraction, values)))
            self.assertEqual(qb.weights(changed), tuple(map(Fraction, changed_values)))
            self.assertIs(index.root.right, changed.root.right)
            rebuilt = qb.build(changed_values, cap)
            self.assertEqual(changed.root.elementary, rebuilt.root.elementary)
            self.assertEqual(changed.root.splits, rebuilt.root.splits)
            self.assertIs(index, qb.reweight(index, 1, 3))

    def test_integer_cdf_overlap_and_all_boundaries(self):
        checked_atoms = 0
        checked_draws = 0
        examples = [[1, 2, 3, 5], [Fraction(1, 2), Fraction(2, 3), Fraction(3, 2), Fraction(4, 3)]]
        for values in examples:
            index = qb.build(values)
            for node in all_index_nodes(index.root):
                if node.size == 1:
                    continue
                for source_quota in range(len(node.splits)):
                    source = node.splits[source_quota]
                    for target_quota in range(len(node.splits)):
                        if source_quota == target_quota:
                            continue
                        target = node.splits[target_quota]
                        for old_left in range(source.low, source.high + 1):
                            before, atom = source.atom(old_left)
                            denominator = atom * target.total
                            expected = {}
                            previous = 0
                            for offset, cumulative in zip(range(len(target.cumulative)), target.cumulative):
                                overlap = max(0, min((before + atom) * target.total, source.total * cumulative) - max(before * target.total, source.total * previous))
                                expected[target.low + offset] = overlap
                                previous = cumulative
                            # Exhaust every integer random draw for these small rows.
                            observed = Counter()
                            for integer_draw in range(denominator):
                                generator = FixedRandom(integer_draw)
                                new_left = qb.couple_left(source, target, old_left, target_quota - source_quota, generator, qb.ResizeStats())
                                observed[new_left] += 1
                            self.assertEqual(dict(observed), {j: width for j, width in expected.items() if width})
                            self.assertEqual(sum(observed.values()), denominator)
                            checked_atoms += 1
                            checked_draws += denominator
        self.assertGreater(checked_atoms, 100)
        self.assertGreater(checked_draws, 1000)
        print(f"Exact CDF check: {checked_atoms} conditional atoms; {checked_draws} integer draws.")

    def test_branching_resizes_and_pointer_sharing(self):
        generator = Random(8927241)
        operations = 0
        for n in [0, 1, 2, 3, 7, 16, 37, 128]:
            cap = min(n, 17)
            index = qb.build([Fraction(generator.randrange(1, 10), generator.randrange(1, 6)) for _ in range(n)], cap)
            history = [qb.sample(index, 0, generator), qb.sample(index, cap, generator)]
            for _ in range(150):
                old = generator.choice(history)
                old_ids = tuple(qb.enumerate_ids(index, old))
                new_quota = generator.randrange(cap + 1)
                result = qb.resize(index, old, new_quota, generator)
                qb.validate_sample(index, result.sample)
                new_ids = tuple(qb.enumerate_ids(index, result.sample))
                self.assertEqual(len(new_ids), new_quota)
                self.assertEqual(result.added, tuple(sorted(set(new_ids) - set(old_ids))))
                self.assertEqual(result.removed, tuple(sorted(set(old_ids) - set(new_ids))))
                self.assertEqual(result.stats.changed_leaves, abs(new_quota - old.count))
                self.assertEqual(len(result.added) + len(result.removed), abs(new_quota - old.count))
                self.assertLessEqual(result.stats.allocations, result.stats.visits)
                if new_quota >= old.count:
                    self.assertLessEqual(set(old_ids), set(new_ids))
                else:
                    self.assertLessEqual(set(new_ids), set(old_ids))
                if new_quota == old.count:
                    self.assertIs(result.sample, old)
                    self.assertEqual(result.stats.visits, 0)
                if index.root is not None:
                    check_pointer_sharing(self, index.root, old.root, result.root)
                delta = abs(new_quota - old.count)
                if delta:
                    height = (n - 1).bit_length()
                    frontier_bound = sum(min(1 << level, delta) for level in range(height + 1))
                    self.assertLessEqual(result.stats.visits, frontier_bound)
                self.assertEqual(tuple(qb.enumerate_ids(index, old)), old_ids)
                history.append(result.sample)
                operations += 1
        print(f"Structural quota checks: {operations} branching resizes.")

    def test_binding_and_input_guards(self):
        index = qb.build([1, 2, 3], 2)
        selected = qb.sample(index, 1, Random(7))
        changed = qb.reweight(index, 0, 4)
        with self.assertRaises(ValueError):
            qb.resize(changed, selected, 1, Random(1))
        with self.assertRaises(ValueError):
            list(qb.enumerate_ids(changed, selected))
        with self.assertRaises(TypeError):
            qb.resize(index, selected.root, 2, Random(2))
        with self.assertRaises(TypeError):
            qb.build([1.0])
        with self.assertRaises(ValueError):
            qb.build([0])
        with self.assertRaises(ValueError):
            qb.build([-1])
        with self.assertRaises(ValueError):
            qb.sample(index, 3)
        empty = qb.build([], 10)
        self.assertEqual(qb.sample(empty, 0).count, 0)
        qb.validate_index(empty)


    def test_membership_rank_select_boundaries(self):
        generator = Random(88731)
        for n in [0, 1, 2, 3, 7, 16, 33]:
            index = qb.build([1 + (i * 7) % 11 for i in range(n)])
            for quota in sorted({0, n // 2, n}):
                selected = qb.sample(index, quota, generator)
                identifiers = tuple(qb.enumerate_ids(index, selected))
                for identifier in range(n):
                    self.assertEqual(qb.contains(index, selected, identifier), identifier in identifiers)
                for boundary in range(n + 1):
                    self.assertEqual(qb.rank(index, selected, boundary), sum(identifier < boundary for identifier in identifiers))
                for position, identifier in zip(range(quota), identifiers):
                    self.assertEqual(qb.select(index, selected, position), identifier)
                self.assertEqual(qb.rank(index, selected, 0), 0)
                self.assertEqual(qb.rank(index, selected, n), quota)
                for invalid in [-1, n]:
                    with self.assertRaises(IndexError):
                        qb.contains(index, selected, invalid)
                for invalid in [-1, n + 1]:
                    with self.assertRaises(IndexError):
                        qb.rank(index, selected, invalid)
                for invalid in [-1, quota]:
                    with self.assertRaises(IndexError):
                        qb.select(index, selected, invalid)
            self.assertEqual(qb.rank(index, None, n), 0)
            if n:
                self.assertFalse(qb.contains(index, None, n - 1))
                old = qb.sample(index, 1, generator)
                changed = qb.reweight(index, 0, 100)
                for query, argument in [(qb.contains, 0), (qb.rank, 0), (qb.select, 0)]:
                    with self.assertRaises(ValueError):
                        query(changed, old, argument)


class PartitionBridgeTests(unittest.TestCase):
    def test_exact_split_and_whole_subset_marginals(self):
        left = [Fraction(1, 2), 2]
        right = [3, Fraction(5, 2), 7]
        old = pb.build_partition(left, right)
        for left_factor, right_factor in [(3, 1), (Fraction(1, 3), 2), (5, 5)]:
            new = pb.rescale(old, left_factor=left_factor, right_factor=right_factor)
            source_weights = left + right
            target_weights = [Fraction(x) * left_factor for x in left] + [Fraction(x) * right_factor for x in right]
            for quota in range(old.max_quota + 1):
                bridge = pb.compile_bridge(old, new, quota)
                p_subsets = subset_law(source_weights, quota)
                q_subsets = subset_law(target_weights, quota)
                p_counts = defaultdict(Fraction)
                q_counts = defaultdict(Fraction)
                for subset, mass in p_subsets.items():
                    p_counts[sum(i < len(left) for i in subset)] += mass
                for subset, mass in q_subsets.items():
                    q_counts[sum(i < len(left) for i in subset)] += mass
                for j, mass in zip(bridge.source_law.support, bridge.source_law.masses):
                    self.assertEqual(Fraction(mass, bridge.source_law.total), p_counts[j])
                for j, mass in zip(bridge.target_law.support, bridge.target_law.masses):
                    self.assertEqual(Fraction(mass, bridge.target_law.total), q_counts[j])
                residual = {j: Fraction(mass, bridge.residual.total) for j, mass in zip(bridge.residual.support, bridge.residual.masses)}
                for subset, target_mass in q_subsets.items():
                    j = sum(i < len(left) for i in subset)
                    retention = bridge.retention[j - bridge.source_law.support[0]]
                    accepted_mass = p_subsets[subset] * retention
                    # Conditional within-side laws agree before/after uniform scaling.
                    rejected_mass = bridge.total_variation * residual.get(j, Fraction(0)) * target_mass / q_counts[j]
                    self.assertEqual(accepted_mass + rejected_mass, target_mass)
                exact_tv = sum((abs(p_subsets[subset] - q_subsets[subset]) for subset in p_subsets), Fraction(0)) / 2
                self.assertEqual(bridge.total_variation, exact_tv)

    def test_partition_repair_and_accepted_pointer_identity(self):
        generator = Random(20261203)
        operations = 0
        for left, right in [([], []), ([], [1, 2]), ([1], []), ([1, 2], [3, 4, 5]), ([1, 3, 5, 7], [2, 4, 8, 16])]:
            old_index = pb.build_partition(left, right)
            for scale in [Fraction(1, 3), 1, 5]:
                new_index = pb.rescale(old_index, left_factor=scale)
                for quota in range(old_index.max_quota + 1):
                    bridge = pb.compile_bridge(old_index, new_index, quota)
                    for _ in range(30):
                        old = pb.sample_partition(old_index, quota, generator)
                        before = tuple(pb.enumerate_partition(old))
                        result = bridge.repair(old, generator)
                        after = tuple(pb.enumerate_partition(result.sample))
                        pb.validate_partition_sample(result.sample)
                        self.assertIs(result.sample.index, new_index)
                        self.assertEqual(len(after), quota)
                        self.assertEqual(result.added, tuple(sorted(set(after) - set(before))))
                        self.assertEqual(result.removed, tuple(sorted(set(before) - set(after))))
                        self.assertEqual(len(result.added), len(result.removed))
                        old_left = sum(i < len(left) for i in before)
                        new_left = sum(i < len(left) for i in after)
                        self.assertEqual(result.replacements, abs(old_left - new_left))
                        if scale > 1:
                            self.assertGreaterEqual(new_left, old_left)
                        elif scale < 1:
                            self.assertLessEqual(new_left, old_left)
                        if result.unchanged:
                            self.assertIs(result.sample.root, old.root)
                            self.assertEqual(result.stats.subtree.visits, 0)
                        else:
                            self.assertGreater(result.replacements, 0)
                        if scale == 1:
                            self.assertTrue(result.unchanged)
                        self.assertEqual(tuple(pb.enumerate_partition(old)), before)
                        operations += 1
        print(f"Structural partition checks: {operations} repairs.")

    def test_bridge_bindings_and_equal_scale_law(self):
        old_index = pb.build_partition([1, 2], [3, 4])
        new_index = pb.rescale(old_index, left_factor=2, right_factor=2)
        bridge = pb.compile_bridge(old_index, new_index, 2)
        self.assertEqual(bridge.total_variation, 0)
        old = pb.sample_partition(old_index, 2, Random(9))
        result = bridge.repair(old, Random(10))
        self.assertIs(result.sample.root, old.root)
        self.assertIs(result.sample.index, new_index)
        with self.assertRaises(ValueError):
            bridge.repair(result.sample, Random(11))
        with self.assertRaises(ValueError):
            pb.compile_bridge(old_index, pb.build_partition([1, 2], [3, 4]), 2)
        with self.assertRaises(ValueError):
            bridge.repair(pb.sample_partition(old_index, 3, Random(12)), Random(13))


if __name__ == "__main__":
    unittest.main(verbosity=2)
