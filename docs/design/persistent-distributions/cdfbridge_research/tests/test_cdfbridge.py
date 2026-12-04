"""Exact differential tests, including persistent branching and dual witnesses."""
from __future__ import annotations

import itertools
import json
import random
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from cdfbridge import Arena, Counters, compare  # noqa: E402

COUNTS = {"checked_pairs": 0, "checked_gap_intervals": 0,
          "branching_updates": 0, "historical_versions_rechecked": 0}


def dense_stats(xs, a, b):
    p = [w / sum(a) for w in a]
    q = [w / sum(b) for w in b]
    delta = [u - v for u, v in zip(p, q)]
    running = F(0)
    ds = []
    for z in delta:
        running += z
        ds.append(running)
    hs = [F(0)]
    w1 = sq = F(0)
    for i in range(len(xs) - 1):
        gap = xs[i + 1] - xs[i]
        w1 += gap * abs(ds[i])
        sq += gap * ds[i] ** 2
        hs.append(hs[-1] + gap * ds[i])
    return p, q, ds, hs, w1, sq


class CDFBridgeTests(unittest.TestCase):
    def check_pair(self, p, q, a=None, b=None):
        a = p.materialize() if a is None else tuple(a)
        b = q.materialize() if b is None else tuple(b)
        xs = p.arena.coordinates
        pp, qq, ds, hs, w1, sq = dense_stats(xs, a, b)
        z = compare(p, q)
        COUNTS["checked_pairs"] += 1
        self.assertEqual(z.w1, w1)
        self.assertEqual(z.cramer_squared, sq)
        self.assertEqual(z.ks, max(map(abs, ds)))
        self.assertEqual(z.min_cdf_gap, min([F(0)] + ds))
        self.assertEqual(z.max_cdf_gap, max([F(0)] + ds))
        self.assertEqual(z.min_integrated_gap, min(hs))
        self.assertEqual(z.max_integrated_gap, max(hs))
        self.assertEqual(z.total_integrated_gap, hs[-1])
        self.assertEqual(z.p_le_st_q, all(d >= 0 for d in ds))
        self.assertEqual(z.q_le_st_p, all(d <= 0 for d in ds))
        self.assertEqual(z.p_le_cx_q, hs[-1] == 0 and max(hs) <= 0)
        self.assertEqual(z.q_le_cx_p, hs[-1] == 0 and min(hs) >= 0)
        self.assertEqual(z.p_le_icx_q, max(hs) <= hs[-1])
        self.assertEqual(z.q_le_icx_p, min(hs) >= hs[-1])
        potential = [z.potential(x) for x in xs]
        self.assertEqual(sum((u - v) * f for u, v, f in zip(pp, qq, potential)), w1)
        self.assertEqual(z.potential_expectation(p), sum(u * f for u, f in zip(pp, potential)))
        self.assertEqual(z.potential_expectation(q), sum(v * f for v, f in zip(qq, potential)))
        self.assertEqual(z.potential_gap(p, q), w1)
        self.assertEqual(z.w1_lower_bound(p, q), w1)
        for i in range(len(xs) - 1):
            COUNTS["checked_gap_intervals"] += 1
            self.assertLessEqual(abs(potential[i + 1] - potential[i]), xs[i + 1] - xs[i])
            self.assertEqual(z.edge_flow(i), ds[i])
            midpoint = (xs[i] + xs[i + 1]) / 2
            self.assertEqual(z.integrated_gap(midpoint), hs[i] + ds[i] * (midpoint - xs[i]))
        for i, x in enumerate(xs):
            self.assertEqual(z.cdf_gap(x), ds[i])
            self.assertEqual(z.integrated_gap(x), hs[i])
            stop = sum(u * max(y - x, 0) for u, y in zip(pp, xs))
            stop -= sum(v * max(y - x, 0) for v, y in zip(qq, xs))
            self.assertEqual(z.stop_loss_gap(x), stop)
        self.assertEqual(z.potential(xs[0] - 7), 0)
        self.assertEqual(z.potential(xs[-1] + 7), potential[-1])
        self.assertEqual(z.integrated_gap(xs[0] - 7), 0)
        self.assertEqual(z.integrated_gap(xs[-1] + 7), hs[-1])
        for value, witness in ((z.min_cdf_gap, z.min_cdf_witness),
                               (z.max_cdf_gap, z.max_cdf_witness)):
            actual = F(0) if witness.side == "left" else z.cdf_gap(witness.coordinate)
            self.assertEqual(value, actual)
        self.assertEqual(z.integrated_gap(z.min_integrated_witness.coordinate), z.min_integrated_gap)
        self.assertEqual(z.integrated_gap(z.max_integrated_witness.coordinate), z.max_integrated_gap)
        if len(xs) > 1:
            self.assertEqual(z.blocks[0].left, xs[0])
            self.assertEqual(z.blocks[-1].right, xs[-1])
            for left, right in zip(z.blocks, z.blocks[1:]):
                self.assertEqual(left.right, right.left)
                self.assertNotEqual(left.sign, right.sign)
                self.assertEqual(left.potential_right, right.potential_left)
        else:
            self.assertEqual(z.blocks, ())
        return z

    def test_exhaustive_binary_distributions(self):
        for n in range(1, 6):
            arena = Arena([F(i * i + i, 3) for i in range(n)])
            arrays = [tuple(map(F, a)) for a in itertools.product((0, 1), repeat=n) if any(a)]
            versions = [arena.build(a) for a in arrays]
            for i, p in enumerate(versions):
                for j, q in enumerate(versions):
                    self.check_pair(p, q, arrays[i], arrays[j])

    def test_random_branching_history(self):
        rng = random.Random(20261203)
        for n in (1, 2, 3, 5, 8, 13, 31, 47):
            xs = []
            pos = F(-10)
            for _ in range(n):
                xs.append(pos)
                pos += F(rng.randint(1, 5), rng.randint(1, 4))
            arena = Arena(xs)
            a = tuple(F(rng.randrange(5), rng.randint(1, 3)) for _ in range(n))
            versions = [arena.build(a)]
            arrays = [a]
            for step in range(100):
                parent = rng.randrange(len(versions))
                previous = versions[parent]
                values = list(arrays[parent])
                op = rng.randrange(3)
                if op == 0:
                    i = rng.randrange(n)
                    w = F(rng.randrange(8), rng.randint(1, 5))
                    child = previous.point_assign(i, w)
                    values[i] = w
                elif op == 1:
                    lo, hi = sorted((rng.randrange(n + 1), rng.randrange(n + 1)))
                    factor = F(rng.randrange(5), rng.randint(1, 4))
                    child = previous.scale_interval(lo, hi, factor)
                    values[lo:hi] = [v * factor for v in values[lo:hi]]
                else:
                    factor = F(rng.randrange(5), rng.randint(1, 4))
                    child = previous.scale_all(factor)
                    values = [v * factor for v in values]
                COUNTS["branching_updates"] += 1
                versions.append(child)
                arrays.append(tuple(values))
                self.assertEqual(child.materialize(), tuple(values))
                self.assertEqual(previous.materialize(), arrays[parent])
                COUNTS["historical_versions_rechecked"] += 1
                self.assertEqual(child.total, sum(values))
                self.assertEqual(child.first_moment, sum(x * v for x, v in zip(xs, values)))
                for _ in range(2):
                    i, j = rng.randrange(len(versions)), rng.randrange(len(versions))
                    if sum(arrays[i]) and sum(arrays[j]):
                        self.check_pair(versions[i], versions[j], arrays[i], arrays[j])
            for version, values in zip(versions, arrays):
                self.assertEqual(version.materialize(), values)
                COUNTS["historical_versions_rechecked"] += 1

    def test_zero_mass_gaps_are_not_skipped(self):
        arena = Arena([0, 1, 2, 17, 18, 40, 50, 100])
        p = arena.build([1, 0, 0, 0, 0, 0, 0, 0])
        q = p.point_assign(0, 0).point_assign(7, 1)
        z = self.check_pair(p, q)
        self.assertEqual(z.w1, 100)
        self.assertEqual(z.cramer_squared, 100)
        self.assertEqual(len(z.blocks), 1)

    def test_shared_proportional_crossing_and_zero_plateau(self):
        arena = Arena(range(16))
        p = arena.build([1, 3, 0, 0, 0, 0, 2, 4, 1, 0, 0, 2, 0, 1, 3, 1])
        q = p.scale_interval(3, 14, 3)
        self.check_pair(p, q)
        q = q.point_assign(0, 20).point_assign(15, 5)
        self.check_pair(p, q)
        n = 32
        arena = Arena(range(n))
        base = arena.build([0] * n)
        p = base.point_assign(0, 1).point_assign(20, 1)
        q = base.point_assign(8, 1).point_assign(31, 1)
        self.check_pair(p, q)

    def test_known_convex_and_stochastic_orders(self):
        arena = Arena([-2, -1, 0, 1, 2])
        point = arena.build([0, 0, 1, 0, 0])
        narrow = arena.build([0, 1, 0, 1, 0])
        wide = arena.build([1, 0, 0, 0, 1])
        self.assertTrue(self.check_pair(point, narrow).p_le_cx_q)
        self.assertTrue(self.check_pair(narrow, wide).p_le_cx_q)
        self.assertFalse(compare(wide, narrow).p_le_cx_q)
        right = arena.build([0, 0, 0, 0, 1])
        z = self.check_pair(point, right)
        self.assertTrue(z.p_le_st_q)
        self.assertTrue(z.p_le_icx_q)
        self.assertFalse(z.p_le_cx_q)

    def test_reusable_dual_certificates(self):
        rng = random.Random(711)
        arena = Arena([i * i for i in range(37)])
        base = arena.build([1] * 37)
        z = compare(base, base.scale_interval(8, 23, 5))
        for _ in range(100):
            av = [F(rng.randint(0, 9), rng.randint(1, 3)) for _ in range(37)]
            bv = [F(rng.randint(0, 9), rng.randint(1, 3)) for _ in range(37)]
            v, w = arena.build(av), arena.build(bv)
            want = sum(a * z.potential(x) for a, x in zip(av, arena.coordinates)) / sum(av)
            stats = Counters()
            self.assertEqual(z.potential_expectation(v, stats=stats), want)
            self.assertLessEqual(z.w1_lower_bound(v, w), compare(v, w).w1)
            self.assertLessEqual(stats.query_visits, 2 * arena.n - 1)

    def test_structural_sensitivity_and_global_scale(self):
        n = 257
        arena = Arena(range(n))
        a = [F(i % 11 + 1) for i in range(n)]
        p = arena.build(a)
        q = p
        for _ in range(200):
            q = q.scale_all(F(3, 2))
        z = self.check_pair(p, q)
        self.assertEqual(z.counters["compare_visits"], 1)
        self.assertEqual(z.w1, 0)
        independent = arena.build(a)
        z = self.check_pair(p, independent)
        self.assertEqual(z.counters["compare_visits"], 2 * n - 1)
        self.assertEqual(z.w1, 0)

    def test_update_allocation_bounds(self):
        for n in (1, 3, 17, 64, 257, 1024):
            arena = Arena(range(n))
            p = arena.build([1] * n)
            stats = Counters()
            p.point_assign(n // 2, 2, stats=stats)
            self.assertLessEqual(stats.core_allocations, (n - 1).bit_length())
            stats = Counters()
            p.scale_interval(n // 3, max(n // 3, 2 * n // 3), 2, stats=stats)
            self.assertLessEqual(stats.core_allocations, 2 * (n - 1).bit_length())

    def test_rejections_and_zero_container_revival(self):
        with self.assertRaises(ValueError):
            Arena([])
        with self.assertRaises(ValueError):
            Arena([0, 0])
        with self.assertRaises(TypeError):
            Arena([0.0, 1.0])
        arena = Arena([0, 1, 2])
        with self.assertRaises(ValueError):
            arena.build([1, -1, 2])
        with self.assertRaises(ValueError):
            arena.build([1, 2])
        p = arena.build([1, 2, 3])
        with self.assertRaises(ValueError):
            p.scale_all(-1)
        with self.assertRaises(ValueError):
            p.scale_interval(0, 1, -1)
        with self.assertRaises(ValueError):
            p.point_assign(0, -1)
        with self.assertRaises(IndexError):
            p.scale_interval(2, 1, 2)
        with self.assertRaises(IndexError):
            p.point_assign(3, 1)
        zero = p.scale_all(0)
        self.assertEqual(zero.materialize(), (0, 0, 0))
        with self.assertRaises(ValueError):
            compare(p, zero)
        revived = zero.point_assign(1, 4)
        self.check_pair(p, revived)
        with self.assertRaises(ValueError):
            compare(p, Arena([0, 1, 2]).build([1, 2, 3]))


def main():
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CDFBridgeTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {"passed": result.wasSuccessful(), "test_methods": result.testsRun,
              "failures": len(result.failures), "errors": len(result.errors),
              "random_seed": 20261203, **COUNTS}
    output = ROOT / "experiments" / "validation.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, sort_keys=True))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
