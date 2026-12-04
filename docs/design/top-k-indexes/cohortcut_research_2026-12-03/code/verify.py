#!/usr/bin/env python3
"""Independent, exact semantic tests and coupling experiments for CohortCut.

The structural oracle is a plain Python list and a fresh sort of (score, id).
It deliberately does not reproduce the segment tree or its repair algorithm.
The sampling experiments use floating-point pseudorandom exponentials only
as empirical checks; all structural tests use exact fractions.
"""

from __future__ import annotations

from dataclasses import asdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import json
import platform
import random
import sys
import time
import unittest
from collections import Counter, defaultdict

from cohortcut import CohortCut, CohortReservoir, Stats


ROOT = Path(__file__).resolve().parents[1]
SEED = 20261203
COUNTS: Counter = Counter()
EVIDENCE: dict = {}


def topk(scores, k):
    """Dense specification, independent of all implementation internals."""
    return frozenset(sorted(range(len(scores)), key=lambda i: (scores[i], i))[:k])


def apply_dense(scores, actions):
    out = list(scores)
    for lo, hi, a, b in actions:
        for i in range(lo, hi):
            out[i] = a * out[i] + b
    return tuple(out)


def mask_runs(mask):
    runs = []
    i = 0
    while i < len(mask):
        if not mask[i]:
            i += 1
            continue
        j = i + 1
        while j < len(mask) and mask[j]:
            j += 1
        runs.append((i, j))
        i = j
    return runs


def pps_subset_law(weights, k):
    """Exact PPSWOR law by enumerating ordered sequential draws.

    This specification does not use exponential clocks.
    """
    weights = tuple(F(w) for w in weights)
    law = defaultdict(F)
    for order in permutations(range(len(weights)), k):
        probability = F(1)
        remaining = sum(weights)
        for i in order:
            probability *= weights[i] / remaining
            remaining -= weights[i]
        law[tuple(sorted(order))] += probability
    assert sum(law.values()) == 1
    return dict(law)


def inclusion_probabilities(law, n):
    return tuple(sum(p for s, p in law.items() if i in s) for i in range(n))


def threshold_candidate_spec(scores, selected):
    """Executable specification of the paper's batched threshold argument.

    All lists are fully sorted here.  This validates the candidate-set logic,
    and makes NO claim to implement the heap-selection complexity bound.
    The extra selected candidate is essential when the unselected side ends.
    """
    n, k = len(scores), len(selected)
    if k == 0:
        return None, frozenset(), 0
    if k == n:
        return max((scores[i], i) for i in range(n)), frozenset(range(n)), 0
    a = sorted(((scores[i], i) for i in selected), reverse=True)
    b = sorted((scores[i], i) for i in range(n) if i not in selected)
    limit = min(k, n - k)
    t = 1
    while b[t - 1] < a[t - 1] and t < limit:
        t = min(2 * t, limit)
    count_a = min(k, t + 1)
    candidates = a[:count_a] + b[:t]
    retained_candidates = sorted(candidates)[:count_a]
    threshold = retained_candidates[-1]
    result = frozenset(i for i, score in enumerate(scores) if (score, i) <= threshold)
    return threshold, result, t


class CohortCutTests(unittest.TestCase):
    def assert_state(self, version, scores, k, *, full_ranges=False):
        scores = tuple(scores)
        expected = topk(scores, k)
        self.assertEqual(version.n, len(scores))
        self.assertEqual(version.k, k)
        self.assertEqual(tuple(version.score(i) for i in range(len(scores))), scores)
        self.assertEqual(tuple(version.selected_ids()), tuple(sorted(expected)))
        self.assertEqual(tuple(version.iter_selected()), tuple(sorted(expected)))
        for rank, expected_id in enumerate(sorted(expected)):
            self.assertEqual(version.select_selected(rank), expected_id)
            COUNTS["selected_rank_select_checks"] += 1
        for invalid_rank in (-1, k):
            with self.assertRaises(IndexError):
                version.select_selected(invalid_rank)
        self.assertEqual(tuple(version.is_selected(i) for i in range(len(scores))),
                         tuple(i in expected for i in range(len(scores))))
        selected_pairs = [(scores[i], i) for i in expected]
        unselected_pairs = [(scores[i], i) for i in range(len(scores)) if i not in expected]
        self.assertEqual(version.threshold, max(selected_pairs) if selected_pairs else None)
        self.assertEqual(version.next_priority, min(unselected_pairs) if unselected_pairs else None)
        self.assertEqual(version.count_selected(0, len(scores)), k)
        if full_ranges:
            for lo in range(len(scores) + 1):
                for hi in range(lo, len(scores) + 1):
                    self.assertEqual(version.count_selected(lo, hi),
                                     sum(i in expected for i in range(lo, hi)))
                    COUNTS["exact_interval_count_checks"] += 1
        COUNTS["exact_version_checks"] += 1
        return expected

    def assert_change(self, before_scores, before_k, change, after_scores, after_k, stats,
                      *, resize=False):
        before = topk(before_scores, before_k)
        after = self.assert_state(change.version, after_scores, after_k)
        self.assertEqual(frozenset(change.entered), after - before)
        self.assertEqual(frozenset(change.left), before - after)
        self.assertEqual(len(change.entered), len(set(change.entered)))
        self.assertEqual(len(change.left), len(set(change.left)))
        self.assertTrue(set(change.entered).isdisjoint(change.left))
        if resize:
            self.assertEqual(stats.exchanges, 0)
        else:
            self.assertEqual(before_k, after_k)
            self.assertEqual(stats.exchanges, len(before - after))
        COUNTS["exact_delta_and_recourse_checks"] += 1
        return change.version

    def test_01_construction_empty_full_and_ties(self):
        for n in (0, 1, 2, 3, 7, 18):
            scores = tuple(F((7 * i + 3) % 5 - 2, (i % 3) + 1) for i in range(n))
            for k in range(n + 1):
                version = CohortCut.from_scores(scores, k)
                self.assert_state(version, scores, k, full_ranges=n <= 7)
                self.assertIs(version.fork(), version)
        for k in range(10):
            version = CohortCut.from_scores((F(4, 7),) * 9, k)
            self.assertEqual(tuple(version.selected_ids()), tuple(range(k)))
            self.assert_state(version, (F(4, 7),) * 9, k)

    def test_02_exact_affine_branches(self):
        scores = (F(7, 3), F(-2), F(0), F(7, 3), F(5))
        coefficients = ((F(1, 2), F(-5, 7)), (F(3), F(2)),
                        (F(1), F(-13)), (F(5, 7), F(11, 3)))
        for k in range(len(scores) + 1):
            base = CohortCut.from_scores(scores, k)
            for lo in range(len(scores) + 1):
                for hi in range(lo, len(scores) + 1):
                    for a, b in coefficients:
                        stats = Stats()
                        change = base.affine(lo, hi, a, b, stats=stats)
                        expected = apply_dense(scores, ((lo, hi, a, b),))
                        self.assert_change(scores, k, change, expected, k, stats)
                        self.assert_state(base, scores, k)
                        COUNTS["exact_affine_branch_cases"] += 1

    def test_03_point_assignments_and_all_resize_targets(self):
        scores = tuple(F((11 * i) % 9 - 4, (i % 4) + 1) for i in range(9))
        for k in range(10):
            base = CohortCut.from_scores(scores, k)
            for i in range(9):
                for value in (F(-2), F(0), F(4, 7), F(5), F(11)):
                    stats = Stats()
                    change = base.set_score(i, value, stats=stats)
                    expected = scores[:i] + (value,) + scores[i + 1:]
                    self.assert_change(scores, k, change, expected, k, stats)
                    COUNTS["point_assignment_cases"] += 1
            for new_k in range(10):
                stats = Stats()
                change = base.resize(new_k, stats=stats)
                self.assert_change(scores, k, change, scores, new_k, stats, resize=True)
                self.assert_state(base, scores, k)
                COUNTS["resize_cases"] += 1

    def test_04_batch_cancellation_and_noncommuting_maps(self):
        scores = tuple(F(i - 8, (i % 3) + 1) for i in range(17))
        for k in (0, 1, 8, 16, 17):
            base = CohortCut.from_scores(scores, k)
            for lo, hi in ((0, 17), (0, 8), (5, 14), (9, 9)):
                a, b = F(7, 3), F(19, 11)
                actions = ((lo, hi, a, b), (lo, hi, 1 / a, -b / a))
                stats = Stats()
                change = base.batch_affine(actions, stats=stats)
                self.assert_change(scores, k, change, scores, k, stats)
                self.assertEqual(stats.exchanges, 0)
                COUNTS["cancelling_batch_cases"] += 1
            actions = ((0, 11, F(2), F(3)), (5, 17, F(3), F(-5)))
            reverse_actions = tuple(reversed(actions))
            expected = apply_dense(scores, actions)
            reversed_expected = apply_dense(scores, reverse_actions)
            self.assertNotEqual(expected, reversed_expected)
            for chosen_actions, chosen_expected in ((actions, expected),
                                                    (reverse_actions, reversed_expected)):
                stats = Stats()
                change = base.batch_affine(chosen_actions, stats=stats)
                self.assert_change(scores, k, change, chosen_expected, k, stats)
        base = CohortCut.from_scores(tuple(map(F, range(32))), 16)
        stats = Stats()
        # Separately repairing the first action would change every selected ID.
        change = base.batch_affine(((16, 32, F(1), F(-1000)),
                                    (16, 32, F(1), F(1000))), stats=stats)
        self.assert_change(tuple(map(F, range(32))), 16, change,
                           tuple(map(F, range(32))), 16, stats)
        self.assertEqual(stats.exchanges, 0)
        COUNTS["large_intermediate_change_cancelled_before_repair"] += 1

    def test_05_random_branching_history(self):
        rng = random.Random(SEED)
        for n in (0, 1, 2, 5, 17, 33):
            initial = tuple(F(rng.randrange(-8, 9), rng.randrange(1, 8)) for _ in range(n))
            k = rng.randrange(n + 1)
            history = [(CohortCut.from_scores(initial, k), initial, k)]
            for step in range(150):
                parent, original, old_k = rng.choice(history)
                mode = rng.randrange(5)
                stats = Stats()
                if mode == 0 and n:
                    index = rng.randrange(n)
                    value = F(rng.randrange(-19, 20), rng.randrange(1, 10))
                    change = parent.set_score(index, value, stats=stats)
                    expected = original[:index] + (value,) + original[index + 1:]
                    new_k = old_k
                    version = self.assert_change(original, old_k, change, expected, new_k, stats)
                elif mode in (1, 2):
                    actions = []
                    for _ in range(1 if mode == 1 else rng.randrange(5)):
                        lo = rng.randrange(n + 1)
                        hi = rng.randrange(lo, n + 1)
                        a = F(rng.randrange(1, 8), rng.randrange(1, 8))
                        b = F(rng.randrange(-9, 10), rng.randrange(1, 8))
                        actions.append((lo, hi, a, b))
                    expected = apply_dense(original, actions)
                    new_k = old_k
                    if mode == 1:
                        change = parent.affine(*actions[0], stats=stats)
                    else:
                        change = parent.batch_affine(actions, stats=stats)
                    version = self.assert_change(original, old_k, change, expected, new_k, stats)
                elif mode == 3:
                    new_k = rng.randrange(n + 1)
                    expected = original
                    change = parent.resize(new_k, stats=stats)
                    version = self.assert_change(original, old_k, change, expected, new_k,
                                                 stats, resize=True)
                else:
                    version = parent.fork()
                    expected, new_k = original, old_k
                    self.assertIs(version, parent)
                    self.assert_state(version, expected, new_k)
                history.append((version, expected, new_k))
                self.assert_state(parent, original, old_k)
                for old_version, old_scores, historical_k in rng.sample(history, min(3, len(history))):
                    self.assert_state(old_version, old_scores, historical_k)
                    COUNTS["historical_preservation_checks"] += 1
                lo = rng.randrange(n + 1)
                hi = rng.randrange(lo, n + 1)
                self.assertEqual(version.count_selected(lo, hi),
                                 sum(i in topk(expected, new_k) for i in range(lo, hi)))
                COUNTS["random_branch_operations"] += 1
            for old_version, old_scores, historical_k in history:
                self.assert_state(old_version, old_scores, historical_k)
                COUNTS["historical_preservation_checks"] += 1

    def test_06_old_version_replay_and_global_action_cost(self):
        scores = tuple(map(F, range(257)))
        base = CohortCut.from_scores(scores, 128)
        action = (128, 257, F(1), F(-1000))
        expected = apply_dense(scores, (action,))
        costs = []
        retained = []
        for _ in range(12):
            stats = Stats()
            change = base.affine(*action, stats=stats)
            retained.append(self.assert_change(scores, 128, change, expected, 128, stats))
            self.assertEqual(stats.exchanges, 128)
            costs.append(asdict(stats))
            self.assert_state(base, scores, 128)
        self.assertTrue(all(c == costs[0] for c in costs))
        for version in retained:
            self.assert_state(version, expected, 128)
        EVIDENCE["replayed_large_exchange"] = {"replays": len(retained), "n": 257,
                                              "k": 128, "counts_per_replay": costs[0]}
        COUNTS["old_version_replays"] += len(retained)
        global_cases = []
        for n in (1, 16, 64, 256, 1024, 4096):
            values = tuple(F((37 * i) % 29 - 9) for i in range(n))
            base = CohortCut.from_scores(values, n // 2)
            stats = Stats()
            change = base.affine(0, n, F(13, 7), F(-17, 11), stats=stats)
            expected = apply_dense(values, ((0, n, F(13, 7), F(-17, 11)),))
            self.assert_change(values, n // 2, change, expected, n // 2, stats)
            self.assertEqual(stats.exchanges, 0)
            self.assertLessEqual(stats.visits, 2)
            self.assertLessEqual(stats.allocations, 2)
            global_cases.append({"n": n, **asdict(stats)})
        EVIDENCE["whole_universe_affine_work"] = global_cases

    def test_07_validation_leaves_versions_unchanged(self):
        scores = (F(1), F(2), F(3))
        base = CohortCut.from_scores(scores, 1)
        invalid_actions = (
            ((-1, 2, F(1), F(0)),), ((0, 4, F(1), F(0)),),
            ((2, 1, F(1), F(0)),), ((0, 3, F(0), F(1)),),
            ((0, 3, F(-1), F(1)),),
            ((0, 3, F(2), F(7)), (0, 4, F(1), F(0))),
        )
        for actions in invalid_actions:
            with self.assertRaises((ValueError, IndexError, TypeError)):
                base.batch_affine(actions)
            self.assert_state(base, scores, 1)
        for k in (-1, 4):
            with self.assertRaises((ValueError, IndexError)):
                base.resize(k)
            with self.assertRaises((ValueError, IndexError)):
                CohortCut.from_scores(scores, k)
        for index in (-1, 3):
            with self.assertRaises((ValueError, IndexError)):
                base.set_score(index, 0)
            with self.assertRaises((ValueError, IndexError)):
                base.score(index)
        self.assert_state(base, scores, 1)

    def test_08_exhaustive_single_cohort_monotonicity(self):
        n = 4
        for weights in product((F(1), F(2)), repeat=n):
            for clocks in product((F(1), F(2)), repeat=n):
                old_scores = tuple(e / w for e, w in zip(clocks, weights))
                old_order = sorted(range(n), key=lambda i: (old_scores[i], i))
                for mask in product((False, True), repeat=n):
                    cohort = frozenset(i for i, yes in enumerate(mask) if yes)
                    for c in (F(1, 2), F(2), F(3)):
                        new_scores = tuple(p / c if mask[i] else p
                                           for i, p in enumerate(old_scores))
                        new_order = sorted(range(n), key=lambda i: (new_scores[i], i))
                        for k in range(n + 1):
                            old = frozenset(old_order[:k])
                            new = frozenset(new_order[:k])
                            if c > 1:
                                self.assertTrue((old & cohort) <= (new & cohort))
                                self.assertTrue((new - cohort) <= (old - cohort))
                            else:
                                self.assertTrue((new & cohort) <= (old & cohort))
                                self.assertTrue((old - cohort) <= (new - cohort))
                            self.assertEqual(len(old - new),
                                             abs(len(new & cohort) - len(old & cohort)))
                            COUNTS["exhaustive_cohort_monotonicity_cases"] += 1

    def test_09_exact_pps_laws_and_common_clock_coupling(self):
        weights = (F(1), F(2), F(3), F(5))
        cohort = frozenset((1, 2))
        factor = F(3)
        new_weights = tuple(w * factor if i in cohort else w
                            for i, w in enumerate(weights))
        k = 2
        old_law = pps_subset_law(weights, k)
        new_law = pps_subset_law(new_weights, k)
        old_inclusion = inclusion_probabilities(old_law, len(weights))
        new_inclusion = inclusion_probabilities(new_law, len(weights))
        lower_bound = sum(abs(a - b) for a, b in zip(old_inclusion, new_inclusion)) / 2
        count_difference = sum(new_inclusion[i] - old_inclusion[i] for i in cohort)
        self.assertEqual(lower_bound, count_difference)
        draws = 120000
        rng = random.Random(SEED + 101)
        old_counts, new_counts = Counter(), Counter()
        total_changes = 0
        weighted_changes = 0
        item_costs = (1, 2, 3, 4)
        for _ in range(draws):
            clocks = [rng.expovariate(1) for _ in weights]
            old = topk([e / float(w) for e, w in zip(clocks, weights)], k)
            new = topk([e / float(w) for e, w in zip(clocks, new_weights)], k)
            self.assertTrue((old & cohort) <= (new & cohort))
            self.assertTrue((new - cohort) <= (old - cohort))
            old_counts[tuple(sorted(old))] += 1
            new_counts[tuple(sorted(new))] += 1
            total_changes += len(old - new)
            weighted_changes += sum(item_costs[i] for i in old ^ new)
        for observed, exact in ((old_counts, old_law), (new_counts, new_law)):
            for subset, probability in exact.items():
                self.assertLess(abs(observed[subset] / draws - float(probability)), 0.006)
        observed_changes = total_changes / draws
        self.assertLess(abs(observed_changes - float(lower_bound)), 0.008)
        weighted_lower_bound = sum(cost * abs(a - b) for cost, a, b
                                   in zip(item_costs, old_inclusion, new_inclusion))
        self.assertLess(abs(weighted_changes / draws - float(weighted_lower_bound)), 0.025)
        EVIDENCE["single_cohort_sampling"] = {
            "weights": list(map(str, weights)), "new_weights": list(map(str, new_weights)),
            "k": k, "cohort": sorted(cohort), "factor": str(factor), "draws": draws,
            "exact_minimum_expected_exchanges": str(lower_bound),
            "observed_expected_exchanges": observed_changes,
            "exact_minimum_expected_weighted_symmetric_difference": str(weighted_lower_bound),
            "observed_expected_weighted_symmetric_difference": weighted_changes / draws,
            "old_subset_law": {str(s): str(p) for s, p in sorted(old_law.items())},
            "new_subset_law": {str(s): str(p) for s, p in sorted(new_law.items())},
            "note": "Monte Carlo evidence only; analytic optimality is proved in the paper.",
        }
        COUNTS["single_cohort_monte_carlo_draws"] += draws

    def test_10_multiple_ratio_counterexample(self):
        weights = (F(3), F(2), F(1))
        new_weights = (F(1), F(2), F(3))
        common_clock_agreement = sum(
            1 / sum(max(weights[j] / weights[i], new_weights[j] / new_weights[i])
                    for j in range(3))
            for i in range(3)
        )
        optimal_agreement = sum(min(a / sum(weights), b / sum(new_weights))
                                for a, b in zip(weights, new_weights))
        self.assertEqual(common_clock_agreement, F(7, 12))
        self.assertEqual(optimal_agreement, F(2, 3))
        self.assertGreater(1 - common_clock_agreement, 1 - optimal_agreement)
        rng = random.Random(SEED + 202)
        draws = 120000
        changes = 0
        for _ in range(draws):
            clocks = [rng.expovariate(1) for _ in weights]
            old = topk([e / float(w) for e, w in zip(clocks, weights)], 1)
            new = topk([e / float(w) for e, w in zip(clocks, new_weights)], 1)
            changes += old != new
        observed = changes / draws
        self.assertLess(abs(observed - 5 / 12), 0.006)
        EVIDENCE["general_batch_coupling_counterexample"] = {
            "weights": list(map(str, weights)), "new_weights": list(map(str, new_weights)),
            "k": 1, "common_clock_expected_exchanges": "5/12",
            "optimal_expected_exchanges": "1/3", "draws": draws,
            "observed_common_clock_expected_exchanges": observed,
            "conclusion": "Minimum expected recourse does not extend to arbitrary multiple ratio classes.",
        }
        COUNTS["counterexample_monte_carlo_draws"] += draws

    def test_11_sampling_facade_exact_branches(self):
        rng = random.Random(SEED + 303)
        n = 19
        clocks = tuple(F(rng.randrange(1, 19), rng.randrange(1, 13)) for _ in range(n))
        weights = tuple(F(rng.randrange(1, 19), rng.randrange(1, 13)) for _ in range(n))
        initial = CohortReservoir.from_weights(weights, 7, clocks=clocks)
        history = [(initial, weights, 7)]
        for _ in range(250):
            parent, old_weights, k = rng.choice(history)
            stats = Stats()
            mode = rng.randrange(4)
            new_weights = list(old_weights)
            new_k = k
            if mode == 0:
                lo = rng.randrange(n + 1)
                hi = rng.randrange(lo, n + 1)
                factor = F(rng.randrange(1, 9), rng.randrange(1, 9))
                change = parent.scale(lo, hi, factor, stats=stats)
                for i in range(lo, hi):
                    new_weights[i] *= factor
            elif mode == 1:
                actions = []
                for _ in range(rng.randrange(5)):
                    lo = rng.randrange(n + 1)
                    hi = rng.randrange(lo, n + 1)
                    factor = F(rng.randrange(1, 9), rng.randrange(1, 9))
                    actions.append((lo, hi, factor))
                    for i in range(lo, hi):
                        new_weights[i] *= factor
                change = parent.scale_batch(actions, stats=stats)
            elif mode == 2:
                index = rng.randrange(n)
                new_weights[index] = F(rng.randrange(1, 23), rng.randrange(1, 11))
                change = parent.set_weight(index, new_weights[index], stats=stats)
            else:
                new_k = rng.randrange(n + 1)
                change = parent.resize(new_k, stats=stats)
            new_weights = tuple(new_weights)
            old_scores = tuple(e / w for e, w in zip(clocks, old_weights))
            new_scores = tuple(e / w for e, w in zip(clocks, new_weights))
            old_set, new_set = topk(old_scores, k), topk(new_scores, new_k)
            self.assertEqual(tuple(change.version.weight(i) for i in range(n)), new_weights)
            self.assertEqual(tuple(change.version.sample_ids()), tuple(sorted(new_set)))
            self.assertEqual(set(change.entered), new_set - old_set)
            self.assertEqual(set(change.left), old_set - new_set)
            self.assertEqual(stats.exchanges, 0 if mode == 3 else len(old_set - new_set))
            self.assertIs(change.version.clocks, parent.clocks)
            self.assertEqual(tuple(parent.weight(i) for i in range(n)), old_weights)
            self.assertEqual(tuple(parent.sample_ids()), tuple(sorted(old_set)))
            history.append((change.version, new_weights, new_k))
            COUNTS["exact_reservoir_branch_operations"] += 1
        for version, values, k in history:
            self.assertEqual(tuple(version.weight(i) for i in range(n)), values)
            self.assertEqual(tuple(version.sample_ids()),
                             tuple(sorted(topk(tuple(e / w for e, w in zip(clocks, values)), k))))
        for bad_weight in (0, -1):
            with self.assertRaises(ValueError):
                initial.set_weight(4, bad_weight)
            with self.assertRaises(ValueError):
                initial.scale(0, n, bad_weight)
        EVIDENCE["reservoir_exact_arithmetic"] = {
            "n": n, "random_branch_operations": 250,
            "clocks": "positive rational test fixtures; these are not claimed to be Exp(1) draws",
        }

    def test_12_batched_threshold_candidate_logic(self):
        # All possible old colorings are tested, so this checks a stronger
        # precondition than updates from an initially valid selected set.
        for n in range(7):
            for scores in product((0, 1), repeat=n):
                for k in range(n + 1):
                    for subset in combinations(range(n), k):
                        selected = frozenset(subset)
                        threshold, actual, t = threshold_candidate_spec(scores, selected)
                        expected = topk(scores, k)
                        self.assertEqual(actual, expected)
                        self.assertEqual(threshold,
                                         max((scores[i], i) for i in expected) if expected else None)
                        changes = len(selected - expected)
                        if 0 < k < n:
                            self.assertLessEqual(changes, t)
                            self.assertLessEqual(t, 2 * (changes + 1))
                        COUNTS["exhaustive_threshold_candidate_cases"] += 1
        rng = random.Random(SEED + 404)
        for _ in range(3000):
            n = rng.randrange(1, 60)
            scores = tuple(F(rng.randrange(-30, 31), rng.randrange(1, 11)) for _ in range(n))
            k = rng.randrange(n + 1)
            selected = frozenset(rng.sample(range(n), k))
            threshold, actual, _ = threshold_candidate_spec(scores, selected)
            expected = topk(scores, k)
            self.assertEqual(actual, expected)
            self.assertEqual(threshold,
                             max((scores[i], i) for i in expected) if expected else None)
            COUNTS["random_threshold_candidate_cases"] += 1
        # If the smaller unselected side is exhausted, the true threshold
        # can be an unchanged selected element; the extra selected candidate
        # is needed to retain it in the candidate set.
        scores = (1, 2, 3, 0)
        selected = frozenset((0, 1, 2))
        threshold, actual, t = threshold_candidate_spec(scores, selected)
        self.assertEqual(t, 1)
        self.assertEqual(threshold, (2, 1))
        self.assertEqual(actual, frozenset((3, 0, 1)))
        wrong_candidates = sorted(((3, 2), (0, 3)))[:1]
        self.assertNotEqual(wrong_candidates[-1], threshold)
        EVIDENCE["batched_threshold_candidate_specification"] = {
            "method": "dense sorted-list specification, not an implementation of heap selection",
            "exhausted_side_regression": {
                "selected_scores": [1, 2, 3], "unselected_scores": [0],
                "correct_threshold": 2, "threshold_without_extra_selected_candidate": 0,
            },
        }

    def test_13_exact_expected_recourse_bound(self):
        for n in range(1, 5):
            for weights in product((F(1), F(2)), repeat=n):
                old_inclusions = {
                    k: inclusion_probabilities(pps_subset_law(weights, k), n)
                    for k in range(n + 1)
                }
                for mask in product((False, True), repeat=n):
                    size = sum(mask)
                    for c in (F(1, 2), F(2), F(3)):
                        updated = tuple(w * c if mask[i] else w
                                        for i, w in enumerate(weights))
                        for k in range(n + 1):
                            old_pi = old_inclusions[k]
                            new_pi = inclusion_probabilities(pps_subset_law(updated, k), n)
                            expected_k = sum(abs(a - b) for a, b in zip(old_pi, new_pi)) / 2
                            cohort_change = abs(sum(new_pi[i] - old_pi[i]
                                                    for i in range(n) if mask[i]))
                            self.assertEqual(expected_k, cohort_change)
                            bound = k * abs(c - 1) / (c + 1)
                            self.assertLessEqual(expected_k, bound)
                            self.assertLessEqual(expected_k, min(k, n - k, size, n - size))
                            if c > 1:
                                for i in range(n):
                                    if mask[i]:
                                        self.assertLessEqual(new_pi[i], c * old_pi[i])
                                    else:
                                        self.assertLessEqual(old_pi[i], c * new_pi[i])
                            COUNTS["exact_expected_recourse_bound_cases"] += 1
        EVIDENCE["expected_recourse_bound"] = {
            "bound": "E[K] <= min(k*abs(c-1)/(c+1), k, n-k, |R|, n-|R|)",
            "verification": "Exact enumeration of PPSWOR ordered-draw laws for n<=4, weights in {1,2}, every cohort and k, c in {1/2,2,3}.",
            "sharpness_note": "The bound is conservative; k=1 admits tanh(abs(log(c))/4) uniformly over the initial cohort mass.",
        }

    def test_14_float_inputs_freeze_before_arithmetic(self):
        raw = (2.0, 3.0, 1.0)
        exact = tuple(F.from_float(x) for x in raw)
        base = CohortCut.from_scores(raw, 1)
        self.assert_state(base, exact, 1)
        huge = 1e300
        expected = tuple(x + F.from_float(huge) for x in exact)
        stats = Stats()
        change = base.affine(0, 3, 1.0, huge, stats=stats)
        self.assert_change(exact, 1, change, expected, 1, stats)
        self.assertEqual(change.version.selected_ids(), (2,))
        self.assertTrue(all(isinstance(change.version.score(i), F) for i in range(3)))
        undone = change.version.affine(0, 3, 1.0, -huge).version
        self.assert_state(undone, exact, 1)
        tiny = 5e-324
        tiny_expected = tuple(x * F.from_float(tiny) for x in exact)
        self.assert_state(base.affine(0, 3, tiny).version, tiny_expected, 1)
        self.assertTrue(all(x > 0 for x in tiny_expected))
        raw_weights = (1e300, 1e-300, 2.0)
        raw_clocks = (1.0, 2.0, 3.0)
        weights = tuple(F.from_float(x) for x in raw_weights)
        clocks = tuple(F.from_float(x) for x in raw_clocks)
        reservoir = CohortReservoir.from_weights(raw_weights, 1, clocks=raw_clocks)
        self.assertEqual(tuple(reservoir.weight(i) for i in range(3)), weights)
        self.assertEqual(reservoir.clocks, clocks)
        after = reservoir.scale(0, 3, huge).version
        self.assertEqual(tuple(after.weight(i) for i in range(3)),
                         tuple(w * F.from_float(huge) for w in weights))
        self.assertEqual(after.sample_ids(), reservoir.sample_ids())
        generated = CohortReservoir.from_weights((1, 2, 3), 1, seed=SEED)
        self.assertTrue(all(isinstance(e, F) and e > 0 for e in generated.clocks))
        for bad in (float("inf"), float("-inf"), float("nan")):
            with self.assertRaises(ValueError):
                CohortCut.from_scores((bad,), 1)
            with self.assertRaises(ValueError):
                base.affine(0, 3, 1, bad)
            with self.assertRaises(ValueError):
                base.set_score(1, bad)
        EVIDENCE["float_input_semantics"] = {
            "policy": "Finite float inputs are frozen as exact binary rationals before arithmetic.",
            "regressions": ["1e300 offset preserves strict priority differences",
                            "5e-324 multiplier does not underflow",
                            "generated approximate exponential clocks are frozen as Fractions"],
        }


class Tee:
    def __init__(self, *streams):
        self.streams = streams

    def write(self, text):
        for stream in self.streams:
            stream.write(text)
            stream.flush()

    def flush(self):
        for stream in self.streams:
            stream.flush()


def main():
    output = ROOT / "results"
    output.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CohortCutTests)
    with (output / "verification.log").open("w", encoding="utf-8") as log:
        result = unittest.TextTestRunner(stream=Tee(sys.stdout, log), verbosity=2).run(suite)
    summary = {
        "command": "python3 code/verify.py", "python": platform.python_version(),
        "seed": SEED, "tests_run": result.testsRun, "successful": result.wasSuccessful(),
        "failures": len(result.failures), "errors": len(result.errors),
        "elapsed_seconds": round(time.perf_counter() - start, 6),
        "coverage_counts": dict(sorted(COUNTS.items())), "evidence": EVIDENCE,
        "scope": "Exact finite structural checks against a dense oracle and reproducible sampling experiments; not formal verification or a wall-clock benchmark.",
    }
    (output / "verification.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: summary[key] for key in
                      ("tests_run", "successful", "failures", "errors", "coverage_counts")}, indent=2))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
