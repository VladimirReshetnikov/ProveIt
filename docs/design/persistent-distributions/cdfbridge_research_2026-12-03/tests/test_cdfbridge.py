"""Independent eager-model and branching-persistence tests for CDFBridge."""

from __future__ import annotations

from dataclasses import FrozenInstanceError, asdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from cdfbridge import Arena, compare, eager_compare, validate  # noqa: E402


class CDFBridgeTests(unittest.TestCase):
    comparisons_checked = 0

    def assert_oracle(self, p, q, p_values=None, q_values=None):
        allocations = p.arena.core_allocations
        result = compare(p, q)
        p_values = p.weights() if p_values is None else tuple(p_values)
        q_values = q.weights() if q_values is None else tuple(q_values)
        oracle = eager_compare(p.arena.coordinates, p_values, q_values)
        for key, expected in oracle.items():
            self.assertEqual(getattr(result, key), expected, key)
        self.assertEqual(p.arena.core_allocations, allocations)

        # Direct payoff oracle, independent of the integrated-CDF formula.
        pt, qt = sum(p_values), sum(q_values)
        stop_losses = [
            sum(w * max(F(0), x - t) for x, w in zip(p.arena.coordinates, p_values)) / pt
            - sum(w * max(F(0), x - t) for x, w in zip(p.arena.coordinates, q_values)) / qt
            for t in p.arena.coordinates
        ]
        mean_difference = (
            sum(x * w for x, w in zip(p.arena.coordinates, p_values)) / pt
            - sum(x * w for x, w in zip(p.arena.coordinates, q_values)) / qt
        )
        self.assertEqual(result.mean_p_minus_q, mean_difference)
        self.assertEqual(result.minimum_stop_loss_difference, min(stop_losses))
        self.assertEqual(result.maximum_stop_loss_difference, max(stop_losses))
        self.assertEqual(result.p_increasing_convex_le_q, max(stop_losses) <= 0)
        self.assertEqual(result.q_increasing_convex_le_p, min(stop_losses) >= 0)
        self.assertEqual(
            result.p_convex_le_q, mean_difference == 0 and max(stop_losses) <= 0
        )
        self.assertEqual(
            result.q_convex_le_p, mean_difference == 0 and min(stop_losses) >= 0
        )
        self.assertEqual(
            result.p_stochastically_le_q, oracle["minimum_cdf_difference"] >= 0
        )
        self.assertEqual(
            result.q_stochastically_le_p, oracle["maximum_cdf_difference"] <= 0
        )
        type(self).comparisons_checked += 1
        return result

    def test_one_coordinate(self):
        arena = Arena([F(-7, 3)])
        p, q = arena.build([2]), arena.build([9])
        result = self.assert_oracle(p, q)
        self.assertEqual(result.wasserstein1, 0)
        self.assertEqual(result.kolmogorov_smirnov, 0)
        self.assertEqual(result.work.synchronization_visits, 1)
        self.assertTrue(result.p_convex_le_q)

    def test_point_masses(self):
        arena = Arena([-3, 0, 2, 19])
        p, q = arena.build([2, 0, 0, 0]), arena.build([0, 0, 0, 7])
        result = self.assert_oracle(p, q)
        self.assertEqual(result.wasserstein1, 22)
        self.assertEqual(result.kolmogorov_smirnov, 1)
        self.assertEqual(result.cdf_squared_l2, 22)
        self.assertTrue(result.p_stochastically_le_q)
        self.assertTrue(result.p_increasing_convex_le_q)
        self.assertFalse(result.p_convex_le_q)

    def test_equal_normalization_and_sharing(self):
        arena = Arena(range(129))
        p = arena.build([i % 7 for i in range(arena.n)])
        before = arena.core_allocations
        q = p.global_scale(F(7, 13))
        self.assertIs(q.root.core, p.root.core)
        self.assertEqual(arena.core_allocations, before)
        result = self.assert_oracle(p, q)
        self.assertEqual(result.work.total_visits, 1)
        self.assertEqual(result.wasserstein1, 0)
        self.assertIs(p.fork(), p)

    def test_zero_gap_regions_cannot_be_skipped(self):
        arena = Arena([0, 1, 10, 100, 1000, 10000, 10001, 10002])
        zero = arena.build([0] * 8)
        p = zero.assign(0, 3).assign(7, 1)
        q = zero.assign(1, 1).assign(6, 3)
        result = self.assert_oracle(p, q)
        self.assertGreater(result.work.both_zero_blocks, 0)
        self.assertGreater(result.wasserstein1, 4900)

    def test_noninvertible_scaling_and_restore(self):
        arena = Arena([0, 3, 4, 11, 20])
        base = arena.build([1, 2, 3, 4, 5])
        empty = base.global_scale(0)
        p = empty.assign(2, F(3, 7))
        q = base.scale(0, 4, 0).assign(0, 2)
        self.assertEqual(empty.weights(), (0, 0, 0, 0, 0))
        self.assertEqual(base.weights(), (1, 2, 3, 4, 5))
        self.assert_oracle(p, q)
        for v in [base, empty, p, q]:
            validate(v)
        with self.assertRaises(ValueError):
            compare(base, empty)

    def test_crossing_at_leaf_and_zero_endpoints(self):
        arena = Arena([0, 1, 4, 8, 20, 21, 35])
        base = arena.build([1, 2, 1, 1, 3, 2, 1])
        candidates = [
            base.assign(0, 0).assign(6, 4),
            base.assign(0, 4).assign(6, 0),
            base.scale(1, 5, 3),
            base.scale(1, 5, 0),
        ]
        for p in candidates:
            for q in candidates:
                self.assert_oracle(p, q)

    def test_independent_builds(self):
        arena = Arena([0, 1, 2, 4, 8, 16, 32, 64])
        p = arena.build([1, 3, 1, 4, 1, 5, 1, 6])
        q = arena.build([1, 3, 1, 4, 1, 5, 1, 6])
        self.assertIsNot(p.root.core, q.root.core)
        result = self.assert_oracle(p, q)
        self.assertEqual(result.wasserstein1, 0)
        self.assertEqual(result.work.synchronization_visits, 15)
        with self.assertRaises(ValueError):
            compare(p, Arena(arena.coordinates).build(p.weights()))

    def test_mean_and_convex_order(self):
        arena = Arena([0, 1, 2])
        concentrated = arena.build([0, 1, 0])
        spread = arena.build([1, 0, 1])
        result = self.assert_oracle(concentrated, spread)
        self.assertTrue(result.p_convex_le_q)
        self.assertFalse(result.q_convex_le_p)
        self.assertFalse(result.p_stochastically_le_q)
        self.assertFalse(result.q_stochastically_le_p)
        self.assertEqual(result.wasserstein1, 1)
        self.assertEqual(result.maximum_integrated_cdf_difference, 0)
        self.assertEqual(result.minimum_integrated_cdf_difference, F(-1, 2))

    def test_ranges_and_raw_metadata(self):
        arena = Arena([0, F(1, 3), F(7, 5), 2, 9, 10, 23])
        p = arena.build([F(i + 1, i + 2) for i in range(7)])
        versions = [p, p.scale(2, 6, F(2, 3)), p.assign(4, 0).global_scale(7)]
        for v in versions:
            values = v.weights()
            validate(v)
            for lo in range(8):
                for hi in range(lo, 8):
                    self.assertEqual(v.range_mass(lo, hi), sum(values[lo:hi]))
                    if lo == 0:
                        self.assertEqual(v.prefix_mass(hi), sum(values[:hi]))
            for i, value in enumerate(values):
                self.assertEqual(v.value(i), value)

    def test_invalid_operations_are_atomic(self):
        for coords in [[], [1, 1], [2, 1]]:
            with self.assertRaises(ValueError):
                Arena(coords)
        with self.assertRaises(TypeError):
            Arena([0, 1.0])
        arena = Arena([0, 1, 2, 3])
        p = arena.build([1, 2, 3, 4])
        before = arena.core_allocations
        invalid = [
            lambda: p.assign(-1, 4),
            lambda: p.assign(4, 4),
            lambda: p.assign(2, -1),
            lambda: p.scale(3, 2, 1),
            lambda: p.scale(0, 5, 1),
            lambda: p.scale(0, 3, -1),
            lambda: p.global_scale(F(-1, 3)),
            lambda: arena.build([1, 2]),
            lambda: arena.build([1, 2, -1, 4]),
        ]
        for operation in invalid:
            with self.assertRaises((ValueError, IndexError)):
                operation()
            self.assertEqual(arena.core_allocations, before)
            self.assertEqual(p.weights(), (1, 2, 3, 4))
        with self.assertRaises(FrozenInstanceError):
            p.root.factor = F(9)
        self.assertIs(p.scale(1, 1, 0), p)
        self.assertIs(p.scale(0, 4, 1), p)

    def test_exhaustive_small_distributions(self):
        arena = Arena([0, 2, 11])
        weights = [w for w in product(range(3), repeat=3) if sum(w)]
        versions = [arena.build(w) for w in weights]
        for p, pv in zip(versions, weights):
            for q, qv in zip(versions, weights):
                self.assert_oracle(p, q, pv, qv)

    def test_exhaustive_small_branches(self):
        arena = Arena(range(5))
        base = arena.build([1, 2, 0, 2, 1])
        versions = [base]
        for lo in range(5):
            for hi in range(lo + 1, 6):
                for factor in [0, F(1, 2), 2]:
                    v = base.scale(lo, hi, factor)
                    if v.total:
                        versions.append(v)
        for index in range(5):
            for weight in [0, 1, 7]:
                versions.append(base.assign(index, weight))
        for p in versions:
            for q in versions:
                self.assert_oracle(p, q)

    def test_randomized_branching_history(self):
        rng = random.Random(20261203)
        n = 19
        coords = []
        x = F(-30)
        for _ in range(n):
            x += F(rng.randrange(1, 9), rng.randrange(1, 5))
            coords.append(x)
        arena = Arena(coords)
        base_values = tuple(F(rng.randrange(6)) for _ in range(n))
        versions = [arena.build(base_values)]
        models = [base_values]
        parents = [-1]
        depths = [0]
        scales = [F(0), F(1, 3), F(1), F(3, 2), F(3)]
        for step in range(350):
            parent = rng.randrange(len(versions))
            values = list(models[parent])
            kind = rng.randrange(10)
            if kind < 5:
                index = rng.randrange(n)
                weight = F(rng.randrange(10), rng.randrange(1, 5))
                version = versions[parent].assign(index, weight)
                values[index] = weight
            elif kind < 9:
                lo, hi = sorted((rng.randrange(n + 1), rng.randrange(n + 1)))
                factor = rng.choice(scales)
                version = versions[parent].scale(lo, hi, factor)
                values[lo:hi] = [value * factor for value in values[lo:hi]]
            else:
                factor = rng.choice(scales)
                version = versions[parent].global_scale(factor)
                values = [value * factor for value in values]
            versions.append(version)
            models.append(tuple(values))
            parents.append(parent)
            depths.append(depths[parent] + 1)
            validate(version)
            self.assertEqual(version.weights(), tuple(values))
            # Recheck older retained versions, not just the latest branch.
            for _ in range(3):
                a, b = rng.randrange(len(versions)), rng.randrange(len(versions))
                self.assertEqual(versions[a].weights(), models[a])
                if sum(models[a]) and sum(models[b]):
                    result = self.assert_oracle(versions[a], versions[b], models[a], models[b])
                    aa, bb = a, b
                    while depths[aa] > depths[bb]:
                        aa = parents[aa]
                    while depths[bb] > depths[aa]:
                        bb = parents[bb]
                    while aa != bb:
                        aa, bb = parents[aa], parents[bb]
                    k = depths[a] + depths[b] - 2 * depths[aa]
                    self.assertLessEqual(result.work.crossing_blocks, 2 * k + 1)

    def test_persistent_replay_has_same_bounded_work(self):
        n = 1024
        arena = Arena(range(n))
        base = arena.build([1 + i % 5 for i in range(n)])
        work_counts = []
        allocated = []
        for _ in range(100):
            old_count = arena.core_allocations
            child = base.scale(137, 891, F(2, 3)).assign(29, 7)
            allocated.append(arena.core_allocations - old_count)
            work_counts.append(asdict(compare(base, child).work))
        self.assertTrue(all(w == work_counts[0] for w in work_counts))
        self.assertTrue(all(a == allocated[0] for a in allocated))
        self.assertLessEqual(allocated[0], 4 * 10)
        self.assertEqual(base.value(29), 5)

    def test_crossing_descent_is_triggered_and_exact(self):
        arena = Arena(range(64))
        base = arena.build([1] * 64)
        p = base.assign(0, 2).assign(63, 100)
        q = base.assign(31, 50)
        result = self.assert_oracle(p, q)
        self.assertGreater(result.work.crossing_internal_nodes, 0)
        self.assertGreater(result.work.crossing_visits, result.work.crossing_blocks)


if __name__ == "__main__":
    outcome = unittest.main(verbosity=2, exit=False)
    print("Exact version-pair comparisons checked:", CDFBridgeTests.comparisons_checked)
    sys.exit(not outcome.result.wasSuccessful())
