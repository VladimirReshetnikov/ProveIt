"""Independent structural and finite-law checks for RefreshTree.

The exhaustive transition tests enumerate old arrays, rejection masks and
residual coordinates using rational probabilities. They drive the actual
implementation with deterministic decision scripts and check the complete
output law, rather than relying on a statistical goodness-of-fit test.
"""

from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random
import unittest
from unittest.mock import patch

from ratio_bridge import RatioBridge, WeightTree
from refreshtree import RefreshTree, Stats, _insert, _delete, _rank, _select


def slow_gap(prob, remaining, rng, stats=None):
    """Independent exact Bernoulli scan, used only as a small-test oracle."""
    for hit in range(1, remaining + 1):
        if rng.randrange(prob.denominator) < prob.numerator:
            return hit
    return remaining + 1


def multiply(values):
    result = F(1)
    for value in values:
        result *= value
    return result


def decision_script(bridge, old, rejected):
    """Prescribe selected OLD ranks; independent of the mutable output index."""
    script = deque()
    order = []
    for run in bridge.runs:
        if run.p_mass <= run.q_mass:
            continue
        probability = 1 - run.q_mass / run.p_mass
        occurrences = sorted((x, slot) for slot, x in enumerate(old)
                             if run.lo <= x < run.hi)
        selected = [i for i, (_, slot) in enumerate(occurrences) if slot in rejected]
        order.extend(occurrences[i][1] for i in selected)
        if probability == 1:
            assert len(selected) == len(occurrences)
            continue
        cursor = 0
        for selected_rank in selected:
            script.append((probability, len(occurrences) - cursor,
                           selected_rank - cursor + 1))
            cursor = selected_rank + 1
        if cursor < len(occurrences):
            script.append((probability, len(occurrences) - cursor,
                           len(occurrences) - cursor + 1))

    def gap(probability, remaining, rng, stats=None):
        expected_p, expected_n, answer = script.popleft()
        assert probability == expected_p and remaining == expected_n
        return answer

    return gap, script, order


class RefreshTreeTests(unittest.TestCase):
    def test_empty_and_input_validation(self):
        p = WeightTree([1, 0, 2]).initial
        empty = RefreshTree.from_values(p, [])
        q = p.set(0, 5)
        refreshed, changes = empty.refresh(q)
        self.assertEqual(refreshed.to_list(), [])
        self.assertEqual(changes, [])
        self.assertIs(refreshed.distribution, q)
        refreshed.audit()
        with self.assertRaises(IndexError):
            empty.get(0)
        with self.assertRaises(ValueError):
            RefreshTree.from_values(p, [1])
        with self.assertRaises(ValueError):
            RefreshTree.from_values(p, [3])
        with self.assertRaises(TypeError):
            RefreshTree.from_values(p, [F(1, 2)])
        with self.assertRaises(ValueError):
            RefreshTree.from_distribution(p, -1)
        with self.assertRaises(ValueError):
            RefreshTree.from_values(WeightTree([0, 0]).initial, [])
        with self.assertRaises(ValueError):
            empty.refresh(WeightTree([1, 1]).initial)
        with self.assertRaises(ValueError):
            empty.refresh(p.scale(0, 3, 0))

    def test_equal_distribution_shares_both_indexes(self):
        p = WeightTree([0, 2, 3, 5]).initial
        pool = RefreshTree.from_values(p, [1, 1, 3, 2, 3])
        q = p.scale(0, 4, 17)
        stats = Stats()
        after, changes = pool.refresh(q, stats=stats)
        self.assertEqual(changes, [])
        self.assertIs(after._occurrences, pool._occurrences)
        self.assertIs(after._slots, pool._slots)
        self.assertEqual(stats.compare_visits, 1)
        self.assertEqual(stats.avl_visits, 0)
        self.assertEqual(stats.slot_visits, 0)
        self.assertEqual(stats.gap_calls, 0)
        self.assertIs(pool.fork(), pool)
        self.assertEqual(after.to_list(), pool.to_list())

    def test_all_replacements_and_zero_revived_support(self):
        p = WeightTree([1, 0, 0, 0]).initial
        q = p.set(0, 0).set(3, 9)
        pool = RefreshTree.from_values(p, [0] * 75)
        stats = Stats()
        result, changes = pool.refresh(q, Random(8), stats=stats,
                                       gap_sampler=lambda *a: self.fail("rho=1 needs no gap"))
        self.assertEqual(result.to_list(), [3] * 75)
        self.assertEqual(pool.to_list(), [0] * 75)
        self.assertEqual(len(changes), 75)
        self.assertEqual(sorted(slot for slot, _, _ in changes), list(range(75)))
        self.assertEqual(stats.rejected_slots, 75)
        self.assertEqual(stats.gap_calls, 0)
        result.audit()
        pool.audit()

    def test_no_hit_avoids_all_pool_allocations(self):
        p = WeightTree([1, 1, 1, 1]).initial
        q = p.scale(1, 3, 2)
        pool = RefreshTree.from_values(p, [0, 1, 2, 3] * 200)
        stats = Stats()
        result, changes = pool.refresh(q, stats=stats,
                                       gap_sampler=lambda p, n, rng, s: n + 1)
        self.assertEqual(changes, [])
        self.assertIs(result._occurrences, pool._occurrences)
        self.assertIs(result._slots, pool._slots)
        self.assertEqual(stats.avl_allocations, 0)
        self.assertEqual(stats.slot_allocations, 0)
        self.assertEqual(stats.gap_calls, 2)
        self.assertLess(stats.avl_visits, 50)

    def test_gap_contract_and_slot_bounds(self):
        p = WeightTree([1, 1]).initial
        q = p.scale(1, 2, 3)
        pool = RefreshTree.from_values(p, [0])
        for value in (0, -1, 3, True, F(1)):
            with self.assertRaises(ValueError):
                pool.refresh(q, gap_sampler=lambda *a, v=value: v)
        for value in (-1, 1):
            with self.assertRaises(IndexError):
                pool.get(value)
        with self.assertRaises(TypeError):
            pool.get(True)

    def test_frozen_rank_order_when_insertions_cross_later_runs(self):
        p = WeightTree([5, 1, 5, 1, 5, 1]).initial
        q = WeightTree([1, 5, 1, 5, 1, 5]).initial
        old = [0, 2, 4, 0, 2, 4, 1, 3, 5]
        pool = RefreshTree.from_values(p, old)
        bridge = RatioBridge(p, q)
        rejected = {0, 1, 2, 3, 4, 5}
        gap, remaining, order = decision_script(bridge, old, rejected)
        # New keys lie both before and after future OLD deficiency positions.
        replacement_coordinates = deque([5, 1, 3, 1, 5, 3])
        with patch.object(RatioBridge, "sample_q_residual",
                          lambda self, *args: replacement_coordinates.popleft()):
            after, changes = pool.refresh(q, gap_sampler=gap)
        self.assertFalse(remaining)
        self.assertFalse(replacement_coordinates)
        self.assertEqual([slot for slot, _, _ in changes], order)
        self.assertEqual(set(slot for slot, _, _ in changes), rejected)
        self.assertEqual(len(changes), len(rejected))
        self.assertEqual(pool.to_list(), old)
        after.audit()

    def test_randomized_branching_history(self):
        rng = Random(90817)
        source = WeightTree([1] * 19).initial
        initial = RefreshTree.from_distribution(source, 67, rng)
        versions = [(initial, initial.to_list())]
        for operation in range(500):
            parent, before = rng.choice(versions)
            target = parent.distribution
            if rng.randrange(2):
                target = target.set(rng.randrange(19), rng.randrange(1, 9))
            else:
                lo = rng.randrange(19)
                hi = rng.randrange(lo + 1, 20)
                target = target.scale(lo, hi, F(rng.randrange(1, 6), rng.randrange(1, 6)))
            after, changes = parent.refresh(target, rng, gap_sampler=slow_gap)
            dense = before[:]
            changed = set()
            for slot, old, new in changes:
                self.assertNotIn(slot, changed)
                changed.add(slot)
                self.assertEqual(dense[slot], old)
                self.assertNotEqual(old, new)
                dense[slot] = new
            self.assertEqual(after.to_list(), dense)
            self.assertEqual(parent.to_list(), before)
            for slot in range(parent.size):
                self.assertEqual(after.get(slot), dense[slot])
            after.audit()
            versions.append((after, dense))
            if operation % 25 == 0:
                for retained, expected in rng.sample(versions, min(12, len(versions))):
                    self.assertEqual(retained.to_list(), expected)
                    retained.audit()
        self.assertEqual(len(versions), 501)

    def test_avl_rank_select_and_persistent_rotations(self):
        rng = Random(35797)
        versions = [(None, set())]
        for _ in range(650):
            root, keys = rng.choice(versions)
            keys = set(keys)
            if keys and rng.randrange(2):
                key = rng.choice(sorted(keys))
                new = _delete(root, key, None)
                keys.remove(key)
            else:
                key = (rng.randrange(8), rng.randrange(500))
                if key in keys:
                    continue
                new = _insert(root, key, None)
                keys.add(key)
            expected = sorted(keys)
            self.assertEqual([_select(new, i, None) for i in range(len(keys))], expected)
            for coordinate in range(9):
                threshold = (coordinate, -1)
                self.assertEqual(_rank(new, threshold, None),
                                 sum(key < threshold for key in keys))
            def check(node):
                if node is None:
                    return 0, 0
                lh, ls = check(node.left)
                rh, rs = check(node.right)
                self.assertLessEqual(abs(lh - rh), 1)
                self.assertEqual(node.height, 1 + max(lh, rh))
                self.assertEqual(node.size, 1 + ls + rs)
                return node.height, node.size
            check(new)
            versions.append((new, keys))
        for root, keys in versions:
            self.assertEqual([_select(root, i, None) for i in range(len(keys))], sorted(keys))

    def _check_full_transition_law(self, p_values, q_values, pool_size):
        p = WeightTree(p_values).initial
        q = WeightTree(q_values).initial
        bridge = RatioBridge(p, q)
        pp = [F(value, sum(p_values)) for value in p_values]
        qq = [F(value, sum(q_values)) for value in q_values]
        residual = [(i, (qq[i] - pp[i]) / bridge.tv)
                    for i in range(len(pp)) if qq[i] > pp[i]]
        output_law = defaultdict(F)
        count_law = defaultdict(F)
        full_joint = defaultdict(F)
        scenarios = 0
        source_support = [i for i, mass in enumerate(pp) if mass]
        for old in product(source_support, repeat=pool_size):
            old_mass = multiply(pp[x] for x in old)
            pool = RefreshTree.from_values(p, old)
            rho = [max(F(0), 1 - qq[x] / pp[x]) for x in old]
            for mask in product((False, True), repeat=pool_size):
                mask_mass = multiply(rho[i] if mask[i] else 1 - rho[i]
                                     for i in range(pool_size))
                if mask_mass == 0:
                    continue
                selected = {i for i in range(pool_size) if mask[i]}
                for replacements in product(residual, repeat=len(selected)):
                    gap, script, order = decision_script(bridge, old, selected)
                    choices = deque(x for x, probability in replacements)
                    path_mass = old_mass * mask_mass * multiply(prob for _, prob in replacements)
                    with patch.object(RatioBridge, "sample_q_residual",
                                      lambda self, *a: choices.popleft()):
                        after, changes = pool.refresh(q, gap_sampler=gap)
                    self.assertFalse(script)
                    self.assertFalse(choices)
                    self.assertEqual([slot for slot, _, _ in changes], order)
                    self.assertEqual(len(changes), len(selected))
                    after.audit()
                    result = tuple(after.to_list())
                    output_law[result] += path_mass
                    count_law[len(changes)] += path_mass
                    full_joint[(old, result)] += path_mass
                    scenarios += 1

        self.assertEqual(sum(output_law.values()), 1)
        for result in product(range(len(pp)), repeat=pool_size):
            self.assertEqual(output_law[result], multiply(qq[y] for y in result))
        for count in range(pool_size + 1):
            expected = F(comb(pool_size, count)) * bridge.tv**count * (1 - bridge.tv)**(pool_size-count)
            self.assertEqual(count_law[count], expected)
        # Product of the exact one-coordinate maximal transition kernels.
        for (old, result), mass in full_joint.items():
            factors = []
            for x, y in zip(old, result):
                if x == y:
                    factors.append(min(pp[x], qq[x]))
                else:
                    factors.append(max(F(0), pp[x] - qq[x])
                                   * max(F(0), qq[y] - pp[y]) / bridge.tv)
            self.assertEqual(mass, multiply(factors))
        self.assertEqual(sum(F(k) * v for k, v in count_law.items()), pool_size * bridge.tv)
        return scenarios

    def test_exhaustive_exact_joint_laws(self):
        total = 0
        total += self._check_full_transition_law([4, 3, 1, 1], [1, 1, 3, 4], 2)
        total += self._check_full_transition_law([3, 2, 0, 1], [1, 0, 2, 3], 2)
        total += self._check_full_transition_law([3, 2, 1], [1, 1, 4], 3)
        self.assertEqual(total, 225)
        print(f"EXACT_REFRESH_SCENARIOS={total}")

    def test_default_sampler_integration(self):
        # This checks actual helper integration, while the exact law tests
        # above isolate data-structure and label/order correctness.
        p = WeightTree([1, 2, 3, 4, 5, 6]).initial
        pool = RefreshTree.from_distribution(p, 150, Random(87))
        q = p.scale(2, 5, 7)
        stats = Stats()
        result, changes = pool.refresh(q, Random(38), stats=stats)
        result.audit()
        self.assertEqual(len(changes), stats.rejected_slots)
        self.assertGreater(stats.gap_calls, 0)
        self.assertGreater(stats.geometric_calls, 0)
        self.assertEqual(pool.size, result.size)


if __name__ == "__main__":
    unittest.main(verbosity=2)
