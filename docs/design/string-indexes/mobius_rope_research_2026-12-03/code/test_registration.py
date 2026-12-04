"""Independent finite-group checks for bounded-outlier registration.

The default suite checks every pair of binary sequences through length six,
and every pair-orbit of P^1(F_2) sequences through length six.  The latter
uses first-occurrence representatives under independent relabelling of the
two sequences; PGL_2(F_2) is the full permutation group on its three points.
Nontrivial cross-ratio constraints are separately tested over F_5 and Q.
"""

from __future__ import annotations

import argparse
from itertools import product
import json
from math import comb
from pathlib import Path
import random
import unittest

from projective import (
    PrimeField, QQ, all_points, apply_matrix, enumerate_pgl2, transform,
)
from registration import (
    IndexMask, SearchStats, fixed_map_lcp, infeasibility_certificate, register,
)
from rope import MobiusRope


COUNTS = {
    "raw_binary_pairs_through_length_6": 0,
    "p1_f2_pair_orbit_representatives_through_length_6": 0,
    "bounded_decision_checks": 0,
    "nontrivial_cross_ratio_random_pairs": 0,
    "fixed_map_lcp_checks": 0,
    "infeasibility_certificates_checked": 0,
    "persistent_index_mask_branches": 0,
}


def group_actions(field):
    points = all_points(field)
    return [(g, {x: apply_matrix(g, x, field) for x in points})
            for g in enumerate_pgl2(field)]


def brute_optimum(source, target, actions):
    return min(sum(action[x] != y for x, y in zip(source, target))
               for _, action in actions)


def canonical_patterns(n, alphabet):
    """Restricted-growth words: one representative of each relabelling orbit."""
    def generate(prefix, used):
        if len(prefix) == n:
            yield tuple(alphabet[j] for j in prefix)
            return
        for j in range(min(len(alphabet), used + 1)):
            yield from generate(prefix + (j,), max(used, j + 1))
    return tuple(generate((), 0))


class RegistrationTests(unittest.TestCase):
    def check_decision(self, arena, a, b, source, target, budget, optimum):
        stats = SearchStats()
        answer = register(arena, a, b, budget, stats=stats)
        COUNTS["bounded_decision_checks"] += 1
        self.assertEqual(answer is not None, optimum <= budget,
                         (source, target, budget, optimum))
        cap = min(budget, len(source))
        all_path_words = sum(comb(cap + r + 1, r + 1) for r in range(4))
        self.assertLessEqual(stats.examined_states, all_path_words)
        self.assertLessEqual(stats.max_anchors, 3)
        if answer is not None:
            expected = tuple(i for i, (x, y) in enumerate(zip(source, target))
                             if apply_matrix(answer.matrix, x, arena.field) != y)
            self.assertEqual(answer.outliers, expected)
            self.assertLessEqual(len(answer.outliers), budget)

    def check_certificate(self, arena, a, b, source, target, actions):
        certificate = infeasibility_certificate(arena, a, b)
        feasible = any(all(action[x] == y for x, y in zip(source, target))
                       for _, action in actions)
        self.assertEqual(certificate is None, feasible)
        if certificate is not None:
            self.assertLessEqual(len(certificate), 4)
            self.assertEqual(len(set(certificate)), len(certificate))
            self.assertFalse(any(
                all(action[source[i]] == target[i] for i in certificate)
                for _, action in actions
            ), (source, target, certificate))
            COUNTS["infeasibility_certificates_checked"] += 1

    def test_exhaustive_binary_pairs_through_length_six(self):
        field = PrimeField(2)
        actions = group_actions(field)
        for n in range(7):
            arena = MobiusRope(field)
            words = tuple(product((0, 1), repeat=n))
            handles = {w: arena.make(w) for w in words}
            for source in words:
                for target in words:
                    optimum = brute_optimum(source, target, actions)
                    budgets = {optimum, max(0, optimum - 1)}
                    for budget in sorted(budgets):
                        self.check_decision(arena, handles[source], handles[target],
                                            source, target, budget, optimum)
                    COUNTS["raw_binary_pairs_through_length_6"] += 1

    def test_exhaustive_three_point_pair_orbits_through_length_six(self):
        field = PrimeField(2)
        actions = group_actions(field)
        self.assertEqual(len(actions), 6)
        for n in range(7):
            arena = MobiusRope(field)
            words = canonical_patterns(n, all_points(field))
            handles = {w: arena.make(w) for w in words}
            for source in words:
                for target in words:
                    a, b = handles[source], handles[target]
                    optimum = brute_optimum(source, target, actions)
                    for budget in sorted({optimum, max(0, optimum - 1)}):
                        self.check_decision(arena, a, b, source, target, budget, optimum)
                    self.check_certificate(arena, a, b, source, target, actions)
                    COUNTS["p1_f2_pair_orbit_representatives_through_length_6"] += 1

    def test_nontrivial_cross_ratios_over_f5(self):
        field = PrimeField(5)
        actions = group_actions(field)
        self.assertEqual(len(actions), 120)
        points = all_points(field)
        rng = random.Random(390227)
        arena = MobiusRope(field)
        # Short arbitrary inputs test both sides of the exact optimum.
        for _ in range(220):
            n = rng.randrange(7)
            source = tuple(rng.choice(points) for _ in range(n))
            target = tuple(rng.choice(points) for _ in range(n))
            a, b = arena.make(source), arena.make(target)
            optimum = brute_optimum(source, target, actions)
            for budget in sorted({optimum, max(0, optimum - 1)}):
                self.check_decision(arena, a, b, source, target, budget, optimum)
            self.check_certificate(arena, a, b, source, target, actions)
            COUNTS["nontrivial_cross_ratio_random_pairs"] += 1
        # Longer inputs use small budgets and include exact transformed data,
        # planted corruptions, and unrelated pairs that must be rejected.
        for case in range(120):
            n = rng.randrange(12, 90)
            source = tuple(rng.choice(points) for _ in range(n))
            if case % 4:
                _, action = rng.choice(actions)
                target = [action[x] for x in source]
                for i in rng.sample(range(n), rng.randrange(5)):
                    target[i] = rng.choice(points)
                target = tuple(target)
            else:
                target = tuple(rng.choice(points) for _ in range(n))
            optimum = brute_optimum(source, target, actions)
            budget = rng.randrange(4)
            self.check_decision(arena, arena.make(source), arena.make(target),
                                source, target, budget, optimum)
            COUNTS["nontrivial_cross_ratio_random_pairs"] += 1

    def test_fixed_map_lcp_and_small_certificates(self):
        field = PrimeField(5)
        actions = group_actions(field)
        points = all_points(field)
        rng = random.Random(665512)
        arena = MobiusRope(field)
        for _ in range(700):
            source = tuple(rng.choice(points) for _ in range(rng.randrange(24)))
            matrix, action = rng.choice(actions)
            if rng.randrange(2):
                target = [action[x] for x in source]
                if target and rng.randrange(2):
                    target[rng.randrange(len(target))] = rng.choice(points)
                target = tuple(target)
            else:
                target = tuple(rng.choice(points) for _ in range(rng.randrange(24)))
            a, b = arena.make(source), arena.make(target)
            expected = 0
            for x, y in zip(source, target):
                if action[x] != y:
                    break
                expected += 1
            self.assertEqual(fixed_map_lcp(arena, a, b, matrix), expected)
            COUNTS["fixed_map_lcp_checks"] += 1
            if len(source) == len(target):
                self.check_certificate(arena, a, b, source, target, actions)
        # Three matching anchors followed by a changed cross-ratio force
        # a genuinely four-point certificate.
        a = arena.make((None, 0, 1, 2))
        b = arena.make((None, 0, 1, 3))
        self.assertEqual(infeasibility_certificate(arena, a, b), (0, 1, 2, 3))

    def test_persistent_rank_tree(self):
        rng = random.Random(110602)
        history = [(IndexMask(97), tuple(range(97)))]
        for _ in range(1600):
            mask, values = rng.choice(history)
            if not values:
                continue
            rank = rng.randrange(len(values))
            self.assertEqual(mask.select(rank), values[rank])
            original, changed = mask.remove_rank(rank)
            self.assertEqual(original, values[rank])
            wanted = values[:rank] + values[rank + 1:]
            self.assertEqual(len(changed), len(wanted))
            self.assertEqual(tuple(changed.select(i) for i in range(len(changed))), wanted)
            history.append((changed, wanted))
            COUNTS["persistent_index_mask_branches"] += 1
        for mask, values in history[::31]:
            self.assertEqual(tuple(mask.select(i) for i in range(len(mask))), values)
        with self.assertRaises(IndexError):
            IndexMask(0).remove_rank(0)

    def test_rational_poles_original_offsets_and_validation(self):
        arena = MobiusRope(QQ)
        source = (None, 0, 1, 2, -1, 0, 3, 2, -1, 5, None, 0)
        matrix = (1, 2, 1, 1)
        target = list(transform(source, matrix, QQ))
        target[1], target[9] = 87, None
        target = tuple(target)
        a, b = arena.make(source), arena.make(target)
        self.assertIsNone(register(arena, a, b, 1))
        answer = register(arena, a, b, 2)
        self.assertIsNotNone(answer)
        self.assertEqual(answer.outliers, (1, 9))
        self.assertEqual(arena.values(a), source)
        self.assertEqual(arena.values(b), target)
        self.assertEqual(register(arena, a, b, 2), answer)
        with self.assertRaises(ValueError):
            register(arena, a, arena.make(()), 0)
        with self.assertRaises(ValueError):
            register(arena, a, b, -1)
        with self.assertRaises(ValueError):
            fixed_map_lcp(arena, a, b, (1, 2, 2, 4))
        other = MobiusRope(QQ)
        with self.assertRaises(ValueError):
            register(arena, a, other.make(source), 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(RegistrationTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {"passed": result.wasSuccessful(), "test_methods": result.testsRun,
              **COUNTS}
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    raise SystemExit(0 if result.wasSuccessful() else 1)
