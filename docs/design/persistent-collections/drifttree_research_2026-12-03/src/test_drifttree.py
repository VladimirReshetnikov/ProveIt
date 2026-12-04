"""Model-based and adversarial checks for the DriftTree reference implementation.

Run: python3 src/test_drifttree.py
The oracle consists of ordinary exact Python lists, independently evaluated.
"""

from __future__ import annotations

import random
import unittest
from fractions import Fraction
from math import log2

from drifttree import DriftArena, DifferenceStatistics


def stats(values):
    return DifferenceStatistics(sum(v != 0 for v in values), sum(values),
                                sum(abs(v) for v in values), sum(v * v for v in values),
                                max((abs(v) for v in values), default=0))


def model_merge(base, left, right, policy):
    output, conflict = [], []
    for i, (b, l, r) in enumerate(zip(base, left, right)):
        if l == b:
            output.append(r)
        elif r == b or l == r:
            output.append(l)
        else:
            output.append({"base": b, "left": l, "right": r}[policy])
            conflict.append(i)
    runs = []
    for i in conflict:
        if runs and runs[-1][1] == i:
            runs[-1] = (runs[-1][0], i + 1)
        else:
            runs.append((i, i + 1))
    return output, tuple(runs), len(conflict)


class DriftTreeTests(unittest.TestCase):
    def check_version(self, version, expected):
        self.assertEqual(version.to_list(), expected)
        self.assertEqual(version.total(), sum(expected))
        self.assertEqual(version.total_squares(), sum(x * x for x in expected))
        self.assertEqual(version.values_at(list(range(len(expected)))), dict(enumerate(expected)))
        for i, value in enumerate(expected):
            self.assertEqual(version[i], value)

    def check_pair(self, left, right, lvalues, rvalues):
        self.assertEqual(left.equal(right), lvalues == rvalues)
        differences = [r - l for l, r in zip(lvalues, rvalues)]
        self.assertEqual(left.difference_statistics(right), stats(differences))
        self.assertEqual(left.dot(right), sum(l * r for l, r in zip(lvalues, rvalues)))
        emitted = [piece.value(i) for piece in left.affine_diff(right)
                   for i in range(piece.start, piece.end)]
        self.assertEqual(emitted, differences)

    def test_all_small_interval_boundaries(self):
        """Exhaust every endpoint pair, including lengths 0,1,2 and padding."""
        for n in range(10):
            arena = DriftArena(n)
            original = [Fraction(i * i * i - 3 * i, i % 3 + 1) for i in range(n)]
            donor_values = [Fraction(7 - i * i, i % 2 + 1) for i in range(n)]
            base, donor = arena.from_values(original), arena.from_values(donor_values)
            self.check_version(base, original)
            for lo in range(n + 1):
                for hi in range(lo, n + 1):
                    alpha, beta = Fraction(2, 3), Fraction(-4, 5)
                    added = base.add_affine(lo, hi, alpha, beta)
                    expected = [x + (alpha + beta * i if lo <= i < hi else 0)
                                for i, x in enumerate(original)]
                    self.check_version(added, expected)
                    copied = base.copy_from(donor, lo, hi)
                    self.check_version(copied, original[:lo] + donor_values[lo:hi] + original[hi:])
                    assigned = base.assign_affine(lo, hi, alpha, beta)
                    self.check_version(assigned,
                                       [alpha + beta * i if lo <= i < hi else x
                                        for i, x in enumerate(original)])
                    self.assertEqual(base.range_sum(lo, hi), sum(original[lo:hi]))
                    self.assertEqual(base.range_squares(lo, hi), sum(x * x for x in original[lo:hi]))
                    self.assertTrue(added.add_affine(lo, hi, -alpha, -beta).equal(base))
            self.check_version(base, original)

    def test_random_branching_histories(self):
        """Historical branches, mixed edits, retained parents and pair queries."""
        rng = random.Random(20261203)
        for n in (0, 1, 2, 3, 7, 17, 32, 65):
            arena = DriftArena(n)
            versions = [arena.from_values([rng.randrange(-20, 21) for _ in range(n)])]
            models = [versions[0].to_list()]
            for step in range(160):
                parent = rng.randrange(len(versions))
                base, model = versions[parent], models[parent]
                lo, hi = sorted((rng.randrange(n + 1), rng.randrange(n + 1)))
                alpha = Fraction(rng.randrange(-9, 10), rng.randrange(1, 5))
                beta = Fraction(rng.randrange(-4, 5), rng.randrange(1, 4))
                choice = rng.randrange(5)
                expected = model.copy()
                if choice == 0:
                    new = base.add_affine(lo, hi, alpha, beta)
                    for i in range(lo, hi):
                        expected[i] += alpha + beta * i
                elif choice == 1:
                    new = base.assign_affine(lo, hi, alpha, beta)
                    for i in range(lo, hi):
                        expected[i] = alpha + beta * i
                elif choice == 2:
                    donor = rng.randrange(len(versions))
                    new = base.copy_from(versions[donor], lo, hi)
                    expected[lo:hi] = models[donor][lo:hi]
                elif choice == 3:
                    new = base.add_trend(alpha, beta)
                    expected = [x + alpha + beta * i for i, x in enumerate(model)]
                else:
                    donor = rng.randrange(len(versions))
                    weight = Fraction(rng.randrange(-2, 4), 3)
                    new = base.blend(versions[donor], weight)
                    expected = [(1 - weight) * x + weight * y
                                for x, y in zip(model, models[donor])]
                versions.append(new)
                models.append(expected)
                self.check_version(new, expected)
                self.check_version(base, model)
                other = rng.randrange(len(versions))
                self.check_pair(new, versions[other], expected, models[other])
                if step % 10 == 0:
                    self.assertTrue(arena.from_values(expected).equal(new))
            for version, model in zip(versions, models):
                self.assertEqual(version.to_list(), model)

    def test_independent_reconstruction_and_cancellation(self):
        n = 513
        arena = DriftArena(n)
        values = [((i * 19 + 17) ** 3 % 1009) - 500 for i in range(n)]
        a = arena.from_values(values)
        b = arena.from_values([x + 31 - 7 * i for i, x in enumerate(values)])
        self.assertIs(a.root, b.root)
        arena.reset_work()
        self.assertTrue(a.same_curvature(b))
        pieces = a.affine_diff(b)
        self.assertEqual(len(pieces), 1)
        self.assertLessEqual(arena.work.node_visits, 2)
        self.assertEqual(arena.work.interner_calls, 0)
        branch = a
        rng = random.Random(48)
        for _ in range(80):
            lo, hi = sorted((rng.randrange(n + 1), rng.randrange(n + 1)))
            alpha, beta = rng.randrange(-30, 31), rng.randrange(-5, 6)
            branch = branch.add_affine(lo, hi, alpha, beta)
            branch = branch.add_affine(lo, hi, -alpha, -beta)
        self.assertTrue(branch.equal(a))
        self.assertIs(branch.root, a.root)

    def test_all_hashes_collide(self):
        """Dictionary collisions must not turn unequal nodes into equal IDs."""
        arena = DriftArena(13, force_hash_collisions=True)
        a = arena.from_values([i * i - 2 * i for i in range(13)])
        b = arena.from_values([i * i + i + 7 for i in range(13)])
        self.assertIs(a.root, b.root)
        c = b.set(6, -900)
        self.assertFalse(c.equal(b))
        self.assertIsNot(c.root, b.root)
        self.check_pair(a, c, a.to_list(), c.to_list())
        self.assertTrue(arena.from_values(c.to_list()).equal(c))
        self.assertTrue(c.set(6, b[6]).equal(b))

    def test_min_max_and_merge_crossings(self):
        """Integer/fractional crossings and agreement at isolated coordinates."""
        rng = random.Random(404)
        for n in (0, 1, 2, 5, 16, 31):
            arena = DriftArena(n)
            for _ in range(60):
                values = [rng.randrange(-10, 11) for _ in range(n)]
                base = arena.from_values(values)
                left = base.add_trend(Fraction(rng.randrange(-10, 11), 2),
                                      Fraction(rng.randrange(-3, 4), 2))
                right = base.add_trend(Fraction(rng.randrange(-10, 11), 3),
                                       Fraction(rng.randrange(-3, 4), 3))
                if n:
                    lo, hi = sorted((rng.randrange(n + 1), rng.randrange(n + 1)))
                    left = left.assign_affine(lo, hi, rng.randrange(-10, 11), rng.randrange(-3, 4))
                    lo, hi = sorted((rng.randrange(n + 1), rng.randrange(n + 1)))
                    right = right.add_affine(lo, hi, rng.randrange(-10, 11), rng.randrange(-3, 4))
                lv, rv = left.to_list(), right.to_list()
                self.check_version(left.pointwise_min(right), [min(l, r) for l, r in zip(lv, rv)])
                self.check_version(left.pointwise_max(right), [max(l, r) for l, r in zip(lv, rv)])
                for policy in ("base", "left", "right"):
                    merged = arena.merge(base, left, right, conflict=policy)
                    expected, intervals, count = model_merge(values, lv, rv, policy)
                    self.check_version(merged.version, expected)
                    self.assertEqual(merged.conflicts, intervals)
                    self.assertEqual(merged.conflict_count, count)

    def test_batch_selection(self):
        rng = random.Random(2027)
        for n in (1, 2, 7, 16, 47, 128):
            arena = DriftArena(n)
            lists = [[rng.randrange(-100, 101) for _ in range(n)] for _ in range(3)]
            sources = [arena.from_values(values) for values in lists]
            for _ in range(25):
                cuts = sorted({0, n, *(rng.randrange(n + 1) for _ in range(14))})
                pieces = [(lo, hi, rng.randrange(3)) for lo, hi in zip(cuts, cuts[1:])]
                expected = [lists[source][i] for lo, hi, source in pieces for i in range(lo, hi)]
                selected = arena.select(sources, pieces)
                self.check_version(selected, expected)
                self.assertTrue(arena.from_values(expected).equal(selected))

    def test_structural_work_scales_with_curvature_events(self):
        for exponent in (8, 10, 12):
            n = 1 << exponent
            arena = DriftArena(n)
            base = arena.from_values([((i * 131 + 97) ** 2) % 65537 for i in range(n)])
            other = base.add_affine(n // 5, 4 * n // 5, 17, -3)
            arena.reset_work()
            events = base.curvature_differences(other)
            self.assertLessEqual(len(events), 4)
            self.assertLessEqual(arena.work.node_visits,
                                 20 * (1 + len(events) * log2(1 + n / max(1, len(events)))))
            for k in (1, 4, 16, 64):
                cuts = [(i * n) // (k + 1) for i in range(k + 2)]
                pieces = [(lo, hi, i % 2) for i, (lo, hi) in enumerate(zip(cuts, cuts[1:]))]
                arena.reset_work()
                chosen = arena.select([base, other], pieces)
                work = arena.work.node_visits
                self.assertLessEqual(work, 100 * (1 + k * log2(1 + n / k)))
                expected = [source[i] for lo, hi, label in pieces
                            for source in ([base, other][label],) for i in range(lo, hi)]
                self.assertEqual(chosen.to_list(), expected)

    def test_rejects_wrong_domains_and_invalid_inputs(self):
        arena = DriftArena(3)
        a = arena.from_values([1, 2, 3])
        with self.assertRaises(TypeError):
            arena.from_values([1, 2.0, 3])
        with self.assertRaises(ValueError):
            a.equal(DriftArena(3).from_values([1, 2, 3]))
        with self.assertRaises(IndexError):
            a.value(3)
        with self.assertRaises(ValueError):
            arena.select([a], [(0, 2, 0)])
        with self.assertRaises(ValueError):
            arena.affine_combine([a, a], [1, 1])


if __name__ == "__main__":
    unittest.main(verbosity=2)
