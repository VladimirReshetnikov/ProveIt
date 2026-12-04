"""Independent model tests and structural-work witnesses for PrefixTransport."""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path
import random
import time
import unittest
from fractions import Fraction as Q

from prefix_transport import (
    PrefixTransport, brute_compare, verify_dual_certificate,
)


COUNTERS = {"oracle_comparisons": 0, "retained_branch_edits": 0,
            "certificate_checks": 0, "invariant_checks": 0,
            "mass_query_checks": 0}

RESULTS_DIR = Path(__file__).resolve().parent.parent / "results"


class PrefixTransportTests(unittest.TestCase):
    def check_pair(self, index, a, b):
        result = index.compare(a, b)
        expected = brute_compare(index.coordinates, index.values(a), index.values(b))
        for name, value in expected.items():
            self.assertEqual(getattr(result, name), value, name)
        self.assertGreaterEqual(result.w1, 0)
        self.assertGreaterEqual(result.cdf_l2, 0)
        self.assertGreaterEqual(result.ks, 0)
        self.assertLessEqual(result.ks, 1)
        self.assertEqual(verify_dual_certificate(index, a, b, result), result.w1)
        self.assertLessEqual(len(result.certificate), 2 * result.stats.frontier_nodes + 1)
        COUNTERS["oracle_comparisons"] += 1
        COUNTERS["certificate_checks"] += 1
        return result

    def check_invariants(self, index, version):
        index.validate(version)
        COUNTERS["invariant_checks"] += 1

    def test_two_point_exact_values(self):
        index = PrefixTransport([-3, 5])
        a, b = index.build([7, 0]), index.build([0, 13])
        result = self.check_pair(index, a, b)
        self.assertEqual((result.w1, result.ks, result.cdf_l2), (8, 1, 8))
        self.assertEqual(result.energy_squared, 16)
        self.assertEqual(result.independent_cross_abs, 8)
        self.assertEqual(result.signed_cdf_integral, 8)
        self.assertEqual(result.self_abs_a, 0)
        self.assertEqual(result.self_abs_b, 0)
        self.assertEqual([(r.start, r.stop, r.slope) for r in result.certificate],
                         [(0, 1, -1)])

    def test_single_coordinate_and_empty_certificate(self):
        index = PrefixTransport([Q(-17, 5)])
        a = index.build([8])
        zero = index.scale(a, 0, 1, 0)
        b = index.assign(zero, 0, Q(9, 7))
        result = self.check_pair(index, a, b)
        self.assertEqual(result.w1, 0)
        self.assertEqual(result.ks, 0)
        self.assertEqual(result.certificate, ())
        self.assertEqual(index.values(zero), (0,))
        self.check_invariants(index, b)

    def test_fractional_coordinates_and_unequal_totals(self):
        index = PrefixTransport([Q(-7, 3), 0, Q(1, 2), Q(17, 5), 9])
        a = index.build([Q(3, 7), 0, 4, Q(2, 3), 6])
        b = index.build([0, 5, Q(1, 11), 4, 1])
        result = self.check_pair(index, a, b)
        reverse = self.check_pair(index, b, a)
        self.assertEqual(result.w1, reverse.w1)
        self.assertEqual(result.cdf_l2, reverse.cdf_l2)
        self.assertEqual(result.signed_cdf_integral, -reverse.signed_cdf_integral)
        for v in (a, b):
            self.check_invariants(index, v)

    def test_prefix_and_range_mass(self):
        index = PrefixTransport([0, 1, 3, 7, 9])
        base = index.build([1, 2, 3, 4, 5])
        scaled = index.scale(index.scale(base, 0, 5, Q(3, 2)), 1, 4, 0)
        assigned = index.assign(scaled, 2, Q(5, 7))
        for version in (base, scaled, assigned):
            values = index.values(version)
            original_root = version._root
            for stop in range(index.n + 1):
                self.assertEqual(index.prefix_mass(version, stop), sum(values[:stop], Q(0)))
                COUNTERS["mass_query_checks"] += 1
            for lo in range(index.n + 1):
                for hi in range(lo, index.n + 1):
                    self.assertEqual(index.range_mass(version, lo, hi),
                                     sum(values[lo:hi], Q(0)))
                    COUNTERS["mass_query_checks"] += 1
            self.assertIs(version._root, original_root)
        with self.assertRaises(IndexError):
            index.prefix_mass(base, -1)
        with self.assertRaises(IndexError):
            index.prefix_mass(base, index.n + 1)
        with self.assertRaises(IndexError):
            index.range_mass(base, 3, 2)

    def test_global_scale_constant_work(self):
        index = PrefixTransport(range(257))
        a = index.build([i % 7 + 1 for i in range(index.n)])
        b = index.scale(a, 0, index.n, Q(19, 7))
        self.assertIs(a._root.core, b._root.core)
        self.assertEqual(b.update_stats.new_cores, 0)
        self.assertEqual(b.update_stats.new_handles, 1)
        result = index.compare(a, b)
        self.assertEqual((result.w1, result.ks, result.cdf_l2), (0, 0, 0))
        self.assertEqual(result.stats.synchronized_visits, 1)
        self.assertEqual(result.stats.frontier_nodes, 1)
        self.assertEqual(result.stats.crossing_visits, 0)
        self.assertEqual(len(result.certificate), 1)
        self.assertEqual(result.certificate[0].slope, 0)
        verify_dual_certificate(index, a, b, result)
        COUNTERS["certificate_checks"] += 1

    def test_assignment_after_zero_without_division(self):
        index = PrefixTransport(range(32))
        a = index.build([i + 1 for i in range(index.n)])
        zero = index.scale(a, 0, index.n, 0)
        b = index.assign(zero, 17, Q(13, 5))
        self.assertEqual(index.values(b), tuple(Q(13, 5) if i == 17 else Q(0)
                                               for i in range(index.n)))
        c = index.assign(b, 3, 2)
        d = index.scale(c, 3, 18, 0)
        e = index.assign(d, 31, 1)
        for v in (zero, b, c, d, e):
            self.check_invariants(index, v)
        self.assertEqual(index.values(zero), (Q(0),) * 32)
        self.check_pair(index, b, e)
        self.check_pair(index, a, c)

    def test_copy_after_lazy_scales_and_zero(self):
        index = PrefixTransport(range(29))
        a = index.build([i % 5 for i in range(index.n)])
        b = index.scale(a, 0, index.n, 3)
        c = index.scale(a, 0, index.n, 0)
        d = index.copy_range(c, b, 3, 25)
        expected = tuple(3 * (i % 5) if 3 <= i < 25 else 0
                         for i in range(index.n))
        self.assertEqual(index.values(d), expected)
        e = index.copy_range(d, a, 0, index.n)
        self.assertIs(e._root, a._root)
        self.assertEqual(e.update_stats.new_cores, 0)
        for v in (a, b, c, d, e):
            self.check_invariants(index, v)
        self.check_pair(index, d, e)
        self.assertEqual(index.values(c), (0,) * index.n)

    def test_exhaustive_independent_tiny_vectors(self):
        for n, alphabet in ((3, (0, 1, 2)), (4, (0, 1))):
            index = PrefixTransport([i * i - 3 for i in range(n)])
            vectors = [v for v in itertools.product(alphabet, repeat=n) if sum(v)]
            versions = [index.build(v) for v in vectors]
            for a in versions:
                self.check_invariants(index, a)
                for b in versions:
                    self.check_pair(index, a, b)

    def test_nonshared_equal_roots_do_not_claim_constant_work(self):
        n = 63
        index = PrefixTransport(range(n))
        a, b = index.build([1] * n), index.build([1] * n)
        result = self.check_pair(index, a, b)
        self.assertEqual(result.stats.synchronized_visits, 2 * n - 1)
        self.assertEqual(result.stats.leaf_frontiers, n)
        self.assertEqual(result.w1, 0)

    def test_multiple_crossings(self):
        index = PrefixTransport([0, 1, 3, 6, 10, 15, 21, 28])
        a = index.build([4, 0, 0, 4, 4, 0, 0, 4])
        b = index.build([0, 4, 4, 0, 0, 4, 4, 0])
        result = self.check_pair(index, a, b)
        slopes = {r.slope for r in result.certificate}
        self.assertTrue({-1, 1}.issubset(slopes))
        self.assertGreaterEqual(len(result.certificate), 4)

    def test_strict_crossing_inside_a_shared_profile(self):
        found = False
        index = PrefixTransport(range(64))
        base = index.build([1] * index.n)
        for left_mass, right_mass in ((9, 13), (3, 17), (17, 8), (21, 31)):
            changed = index.assign(index.assign(base, 0, left_mass), 63, right_mass)
            result = self.check_pair(index, changed, base)
            if result.stats.crossing_profiles:
                self.assertGreater(result.stats.crossing_visits, 0)
                found = True
        self.assertTrue(found)

    def test_branch_histories_against_array_model(self):
        for seed in range(12):
            rng = random.Random(1729 + seed)
            n = rng.randint(1, 24)
            coords = []
            current = Q(-5)
            for _ in range(n):
                current += Q(rng.randint(1, 7), rng.randint(1, 4))
                coords.append(current)
            index = PrefixTransport(coords)
            initial = tuple(Q(rng.randint(0, 6)) for _ in range(n))
            versions = [index.build(initial)]
            models = [initial]
            for step in range(200):
                parent_i = rng.randrange(len(versions))
                parent, model = versions[parent_i], list(models[parent_i])
                operation = rng.randrange(3)
                if operation == 0:
                    i = rng.randrange(n)
                    value = Q(rng.randint(0, 9), rng.randint(1, 5))
                    successor = index.assign(parent, i, value)
                    model[i] = value
                else:
                    lo, hi = sorted((rng.randrange(n + 1), rng.randrange(n + 1)))
                    if operation == 1:
                        multiplier = Q(rng.randint(0, 5), rng.randint(1, 4))
                        successor = index.scale(parent, lo, hi, multiplier)
                        model[lo:hi] = [x * multiplier for x in model[lo:hi]]
                    else:
                        source_i = rng.randrange(len(versions))
                        successor = index.copy_range(parent, versions[source_i], lo, hi)
                        model[lo:hi] = models[source_i][lo:hi]
                versions.append(successor)
                models.append(tuple(model))
                COUNTERS["retained_branch_edits"] += 1
                self.assertEqual(index.values(successor), tuple(model))
                self.assertEqual(index.values(parent), models[parent_i])
                self.assertEqual(successor.total, sum(model, Q(0)))
                stop = step % (n + 1)
                lo, hi = min(stop, n // 2), max(stop, n // 2)
                self.assertEqual(index.prefix_mass(successor, stop),
                                 sum(model[:stop], Q(0)))
                self.assertEqual(index.range_mass(successor, lo, hi),
                                 sum(model[lo:hi], Q(0)))
                COUNTERS["mass_query_checks"] += 2
                height = math.ceil(math.log2(n)) if n > 1 else 0
                self.assertLessEqual(successor.update_stats.new_cores, 4 * height + 1)
                self.assertLessEqual(successor.update_stats.new_handles, 16 * height + 1)
                if step % 11 == 0:
                    self.check_invariants(index, successor)
                if step % 4 == 0:
                    positive = [i for i, m in enumerate(models) if sum(m) > 0]
                    if positive:
                        ai, bi = rng.choice(positive), rng.choice(positive)
                        self.check_pair(index, versions[ai], versions[bi])
            for _ in range(10):
                old = rng.randrange(len(versions))
                self.assertEqual(index.values(versions[old]), models[old])

    def test_point_restoration_is_exact_without_hash_consing(self):
        index = PrefixTransport(range(65))
        a = index.build([1] * index.n)
        b = index.assign(index.assign(a, 28, 7), 28, 1)
        self.assertIsNot(a._root.core, b._root.core)
        result = self.check_pair(index, a, b)
        self.assertEqual(result.w1, 0)
        self.assertLess(result.stats.synchronized_visits, 2 * index.n - 1)

    def test_complexity_witnesses(self):
        rows = []
        for exponent in range(4, 15):
            n = 2 ** exponent
            index = PrefixTransport(range(n))
            base = index.build([1] * n)
            changed = index.assign(base, n // 3, 3)
            result = index.compare(base, changed)
            self.assertLessEqual(changed.update_stats.new_cores, exponent + 1)
            self.assertLessEqual(result.stats.synchronized_visits, 2 * exponent + 1)
            self.assertLessEqual(result.stats.crossing_visits, 4 * exponent + 2)
            self.assertEqual(result.stats.frontier_nodes, exponent + 1)
            rows.append({"n": n, "point_new_cores": changed.update_stats.new_cores,
                         "comparison_nodes": result.stats.synchronized_visits,
                         "frontier": result.stats.frontier_nodes,
                         "crossing_visits": result.stats.crossing_visits,
                         "certificate_runs": len(result.certificate)})
        RESULTS_DIR.mkdir(parents=True, exist_ok=True)
        (RESULTS_DIR / "work_witnesses.json").write_text(
            json.dumps(rows, indent=2) + "\n")

    def test_argument_validation(self):
        with self.assertRaises(ValueError):
            PrefixTransport([])
        with self.assertRaises(ValueError):
            PrefixTransport([0, 0])
        with self.assertRaises(TypeError):
            PrefixTransport([0.0, 1.0])
        index = PrefixTransport([0, 1])
        a, zero = index.build([1, 2]), index.build([0, 0])
        with self.assertRaises(ValueError):
            index.compare(a, zero)
        with self.assertRaises(ValueError):
            index.assign(a, 0, -1)
        with self.assertRaises(ValueError):
            index.scale(a, 0, 2, -2)
        with self.assertRaises(IndexError):
            index.scale(a, 0, 3, 2)
        with self.assertRaises(IndexError):
            index.assign(a, 3, 2)
        with self.assertRaises(ValueError):
            index.build([1])
        with self.assertRaises(ValueError):
            index.compare(a, PrefixTransport([0, 1]).build([1, 2]))
        without = index.compare(a, a, certificate=False)
        self.assertIsNone(without.certificate)
        self.assertEqual(without.w1, 0)


if __name__ == "__main__":
    started = time.perf_counter()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(PrefixTransportTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = dict(COUNTERS, tests_run=result.testsRun,
                  successful=result.wasSuccessful(),
                  failures=len(result.failures), errors=len(result.errors),
                  elapsed_seconds=round(time.perf_counter() - started, 3),
                  seeds=[1729 + i for i in range(12)])
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    (RESULTS_DIR / "test_results.json").write_text(
        json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if result.wasSuccessful() else 1)
