#!/usr/bin/env python3
"""Exact and semantic verification for the Rank-Transport Reservoir prototype.

Run from any directory with Python 3.10+:
    python3 test_rank_transport.py

The exact tests enumerate the *production implementation's* random choices,
not an independently substituted transition algorithm. All probabilities are
fractions. Larger tests check structural sharing and persistence separately.
"""
from __future__ import annotations

import csv
import json
import math
import random
import sys
import time
import unittest
from collections import Counter, defaultdict
from dataclasses import asdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from rank_transport import Arena, Stats, refresh, sample_uniform


RESULTS = Path(__file__).resolve().parents[1] / "results"
COUNTS: Counter[str] = Counter()
KERNEL_ROWS: list[dict] = []


def subsets(values, size=None):
    values = tuple(sorted(values))
    sizes = range(len(values) + 1) if size is None else (size,)
    for k in sizes:
        yield from combinations(values, k)


def mask_items(mask, height=2):
    return tuple(i for i in range(1 << height) if mask & (1 << i))


class NeedChoice(Exception):
    def __init__(self, stop):
        self.stop = stop


class TapeRandom:
    """Replay a finite prefix of uniform integers; request the next branch."""

    def __init__(self, tape):
        self.tape = tape
        self.index = 0

    def randrange(self, stop):
        if not isinstance(stop, int) or stop <= 0:
            raise AssertionError(f"Invalid randrange bound: {stop!r}")
        if self.index == len(self.tape):
            if stop > 1000:
                raise AssertionError("Exhaustive test unexpectedly escaped the small universe")
            raise NeedChoice(stop)
        answer = self.tape[self.index]
        self.index += 1
        if not 0 <= answer < stop:
            raise AssertionError("Random prefix was replayed with inconsistent bounds")
        return answer


class ForbiddenRandom:
    def randrange(self, stop):
        raise AssertionError("This operation must use no randomness")


def enumerate_random_choices(operation):
    """Yield exact (return value, probability) pairs from a small program."""
    pending = [((), Fraction(1))]
    while pending:
        tape, probability = pending.pop()
        rng = TapeRandom(tape)
        try:
            answer = operation(rng)
        except NeedChoice as request:
            weight = probability / request.stop
            pending.extend((tape + (j,), weight) for j in range(request.stop))
        else:
            if rng.index != len(tape):
                raise AssertionError("Program did not consume the complete random prefix")
            yield answer, probability


def encoded_fraction(value):
    return {"numerator": value.numerator, "denominator": value.denominator}


class Verification(unittest.TestCase):
    maxDiff = None

    def assert_delta(self, arena, before, result):
        after = frozenset(arena.items(result.root))
        self.assertEqual(tuple(result.removed), tuple(sorted(before - after)))
        self.assertEqual(tuple(result.added), tuple(sorted(after - before)))
        self.assertEqual(len(result.removed), len(result.added))
        COUNTS["delta_log_checks"] += 1
        return after

    def test_all_small_support_differences(self):
        arena = Arena(2)
        roots = [arena.from_items(mask_items(m)) for m in range(16)]
        for a_mask in range(16):
            a = set(mask_items(a_mask))
            for b_mask in range(16):
                b = set(mask_items(b_mask))
                bridge = arena.compile_difference(roots[a_mask], roots[b_mask])
                self.assertEqual(set(arena.items(bridge.removed_root)), a - b)
                self.assertEqual(set(arena.items(bridge.added_root)), b - a)
                self.assertEqual(bridge.removed_count, len(a - b))
                self.assertEqual(bridge.added_count, len(b - a))
                COUNTS["support_difference_pairs"] += 1

    def test_all_small_complement_selections(self):
        arena = Arena(2)
        for b_mask in range(16):
            b = frozenset(mask_items(b_mask))
            b_root = arena.from_items(b)
            for selected in subsets(b):
                s_root = arena.from_items(selected)
                expected = sorted(b - set(selected))
                for q, item in enumerate(expected):
                    self.assertEqual(arena.complement_select(b_root, s_root, q), item)
                    COUNTS["complement_select_checks"] += 1

    def test_exact_initial_sample_law(self):
        arena = Arena(2)
        for a_mask in range(16):
            a = mask_items(a_mask)
            root = arena.from_items(a)
            for k in range(len(a) + 1):
                law = defaultdict(Fraction)
                for result, mass in enumerate_random_choices(
                    lambda rng: sample_uniform(arena, root, k, rng)
                ):
                    law[tuple(arena.items(result))] += mass
                    COUNTS["initial_sampler_random_leaves"] += 1
                expected = Fraction(1, math.comb(len(a), k))
                self.assertEqual(set(law), set(subsets(a, k)))
                self.assertTrue(all(mass == expected for mass in law.values()))
                COUNTS["initial_sampler_laws"] += 1

    def test_exact_transition_kernels(self):
        """Every A,B subset of four points, every feasible k, every input X."""
        arena = Arena(2)
        roots = [arena.from_items(mask_items(m)) for m in range(16)]
        for a_mask in range(16):
            a = frozenset(mask_items(a_mask))
            for b_mask in range(16):
                b = frozenset(mask_items(b_mask))
                a_root, b_root = roots[a_mask], roots[b_mask]
                bridge = arena.compile_difference(a_root, b_root)
                for k in range(min(len(a), len(b)) + 1):
                    output_law = defaultdict(Fraction)
                    expected_changes = Fraction(0)
                    unchanged_probability = Fraction(0)
                    input_count = math.comb(len(a), k)
                    leaf_count = 0
                    for x_tuple in subsets(a, k):
                        x = frozenset(x_tuple)
                        x_root = arena.from_items(x)
                        conditional_total = Fraction(0)

                        def transition(rng):
                            return refresh(arena, a_root, b_root, x_root, rng,
                                           difference=bridge)

                        for result, conditional_mass in enumerate_random_choices(transition):
                            leaf_count += 1
                            conditional_total += conditional_mass
                            y = self.assert_delta(arena, x, result)
                            self.assertEqual(len(y), k)
                            self.assertTrue(y <= b)
                            self.assertEqual(frozenset(arena.items(x_root)), x)
                            mass = conditional_mass / input_count
                            output_law[tuple(sorted(y))] += mass
                            expected_changes += mass * len(x - y)
                            if x == y:
                                unchanged_probability += mass
                            common = a & b
                            if len(a) <= len(b):
                                self.assertTrue((y & common) <= (x & common))
                            if len(a) >= len(b):
                                self.assertTrue((x & common) <= (y & common))
                        self.assertEqual(conditional_total, 1)
                        COUNTS["exact_conditional_kernels"] += 1

                    self.assertEqual(set(output_law), set(subsets(b, k)))
                    uniform_mass = Fraction(1, math.comb(len(b), k))
                    self.assertTrue(all(mass == uniform_mass for mass in output_law.values()))
                    largest = max(len(a), len(b))
                    optimal_changes = Fraction(k * (largest - len(a & b)), largest) if largest else Fraction(0)
                    maximal_unchanged = Fraction(math.comb(len(a & b), k), math.comb(largest, k))
                    self.assertEqual(expected_changes, optimal_changes)
                    self.assertEqual(unchanged_probability, maximal_unchanged)
                    COUNTS["exact_transition_laws"] += 1
                    COUNTS["exact_transition_random_leaves"] += leaf_count
                    COUNTS["growing_transition_laws" if len(a) < len(b) else "nongrowing_transition_laws"] += 1
                    KERNEL_ROWS.append({
                        "A_mask": a_mask, "B_mask": b_mask, "a": len(a), "b": len(b),
                        "intersection": len(a & b), "k": k, "input_subsets": input_count,
                        "random_leaves": leaf_count, "output_subsets": len(output_law),
                        "expected_replacements": str(expected_changes),
                        "maximal_unchanged_probability": str(unchanged_probability),
                        "uniform": True, "mean_optimal": True, "agreement_optimal": True,
                    })

    def test_equal_population_size_uses_no_randomness(self):
        arena = Arena(2)
        for a_mask in range(16):
            a = set(mask_items(a_mask))
            for b_mask in range(16):
                b = set(mask_items(b_mask))
                if len(a) != len(b):
                    continue
                ar, br = arena.from_items(a), arena.from_items(b)
                for x in subsets(a):
                    result = refresh(arena, ar, br, arena.from_items(x), ForbiddenRandom())
                    self.assert_delta(arena, frozenset(x), result)
                    COUNTS["equal_size_rng_free_transitions"] += 1

    def test_random_branching_updates_and_canonical_content(self):
        rng = random.Random(2026120301)
        arena = Arena(8)
        versions = [(arena.empty, frozenset()), (arena.full, frozenset(range(256)))]
        for step in range(700):
            old_root, old_set = rng.choice(versions)
            lo, hi = sorted((rng.randrange(257), rng.randrange(257)))
            present = bool(rng.randrange(2))
            new_root = arena.assign(old_root, lo, hi, present)
            interval = set(range(lo, hi))
            expected = old_set | interval if present else old_set - interval
            self.assertEqual(frozenset(arena.items(new_root)), expected)
            self.assertEqual(frozenset(arena.items(old_root)), old_set)
            shuffled = list(expected)
            rng.shuffle(shuffled)
            rebuilt = arena.from_items(shuffled)
            self.assertEqual(new_root, rebuilt, "Hash-consing must identify equal bit sets")
            self.assertEqual(arena.count(new_root), len(expected))
            ordered = sorted(expected)
            for q in (0, len(ordered) // 2, len(ordered) - 1):
                if ordered:
                    self.assertEqual(arena.select(new_root, q), ordered[q])
            for key in (0, lo, hi, 256):
                self.assertEqual(arena.rank(new_root, key), sum(x < key for x in expected))
            for _ in range(2):
                root, old = rng.choice(versions)
                self.assertEqual(frozenset(arena.items(root)), old)
            versions.append((new_root, frozenset(expected)))
            COUNTS["random_persistent_range_edits"] += 1
            COUNTS["canonical_rebuild_checks"] += 1

    def test_random_branching_refresh_and_exact_deltas(self):
        rng = random.Random(2026120302)
        arena = Arena(7)
        supports = [(arena.full, frozenset(range(128)))]
        for _ in range(120):
            root, values = rng.choice(supports)
            lo, hi = sorted((rng.randrange(129), rng.randrange(129)))
            present = bool(rng.randrange(2))
            root2 = arena.assign(root, lo, hi, present)
            patch = frozenset(range(lo, hi))
            values2 = values | patch if present else values - patch
            supports.append((root2, values2))
        sample_versions = []
        for trial in range(500):
            (ar, a), (br, b) = rng.choice(supports), rng.choice(supports)
            k = rng.randrange(min(len(a), len(b)) + 1)
            sr = sample_uniform(arena, ar, k, rng)
            old = frozenset(arena.items(sr))
            bridge = arena.compile_difference(ar, br)
            seed = rng.randrange(1 << 30)
            result = refresh(arena, ar, br, sr, random.Random(seed), difference=bridge, validate=True)
            direct = refresh(arena, ar, br, sr, random.Random(seed), validate=True)
            self.assertEqual(result.root, direct.root)
            self.assertEqual(result.removed, direct.removed)
            self.assertEqual(result.added, direct.added)
            new = self.assert_delta(arena, old, result)
            self.assertEqual(len(new), k)
            self.assertTrue(new <= b)
            self.assertEqual(frozenset(arena.items(sr)), old)
            self.assertEqual(frozenset(arena.items(ar)), a)
            self.assertEqual(frozenset(arena.items(br)), b)
            sample_versions.extend(((sr, old), (result.root, new)))
            old_sample_root, old_sample = rng.choice(sample_versions)
            self.assertEqual(frozenset(arena.items(old_sample_root)), old_sample)
            COUNTS["random_branching_refreshes"] += 1

    def test_large_sparse_integer_universe(self):
        arena = Arena(40)
        u = arena.universe_size
        rng = random.Random(2026120303)
        keys = {0, 1, u - 1, u // 2, u // 2 - 1}
        keys.update(rng.randrange(u) for _ in range(80))
        ordered = sorted(keys)
        root = arena.from_items(keys)
        self.assertEqual(list(arena.items(root)), ordered)
        for q, key in enumerate(ordered):
            self.assertEqual(arena.rank(root, key), q)
            self.assertEqual(arena.select(root, q), key)
            self.assertTrue(arena.contains(root, key))
        self.assertEqual(arena.rank(root, u), len(keys))
        kept = set(ordered[::3])
        sr = arena.from_items(kept)
        complement = sorted(keys - kept)
        for q, key in enumerate(complement):
            self.assertEqual(arena.complement_select(root, sr, q), key)
        removed = set(ordered[1::4])
        added = {u // 3, u // 5, 17, 19}
        target_set = (keys - removed) | added
        target = arena.from_items(target_set)
        k = min(13, len(target_set))
        initial = arena.from_items(rng.sample(ordered, k))
        before = frozenset(arena.items(initial))
        result = refresh(arena, root, target, initial, rng, validate=True)
        after = self.assert_delta(arena, before, result)
        self.assertTrue(after <= target_set)
        self.assertEqual(len(after), k)
        COUNTS["large_universe_checked_keys"] += len(ordered)

    def test_large_compressed_unchanged_sample(self):
        """A 2^38-member sample must not be enumerated just to stay unchanged."""
        arena = Arena(40)
        u = arena.universe_size
        d = math.isqrt(u) + 3
        k = u // 4
        ar = arena.assign(arena.empty, 0, u // 2)
        br = arena.assign(arena.empty, d, u // 2 + d)
        sr = arena.assign(arena.empty, d + 1, d + 1 + k)
        bridge_stats = Stats()
        difference = arena.compile_difference(ar, br, bridge_stats)
        result = refresh(arena, ar, br, sr, ForbiddenRandom(), difference=difference)
        self.assertEqual(result.root, sr)
        self.assertEqual(result.removed, ())
        self.assertEqual(result.added, ())
        self.assertEqual(result.stats.enumerate_visits, 0)
        self.assertEqual(result.stats.pair_visits, 0)
        self.assertLess(result.stats.structural_visits, 1000)
        self.assertLess(bridge_stats.structural_visits, 1000)
        COUNTS["compressed_no_hit_sample_size"] = k
        COUNTS["compressed_no_hit_refresh_visits"] = result.stats.structural_visits
        COUNTS["compressed_no_hit_bridge_visits"] = bridge_stats.structural_visits


def main():
    RESULTS.mkdir(parents=True, exist_ok=True)
    started = time.perf_counter()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Verification)
    outcome = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {
        "program": "test_rank_transport.py",
        "method": "Exact rational enumeration of production randrange branches plus deterministic and branching semantic checks",
        "python": sys.version.split()[0],
        "test_methods": outcome.testsRun,
        "passed": outcome.wasSuccessful(),
        "failures": len(outcome.failures),
        "errors": len(outcome.errors),
        "elapsed_seconds": time.perf_counter() - started,
        "counts": dict(sorted(COUNTS.items())),
        "exact_enumeration_universe_size": 4,
        "randomized_test_seeds": [2026120301, 2026120302, 2026120303],
        "notes": [
            "All output probabilities and optimality comparisons are exact Fraction values; no statistical goodness-of-fit threshold is used.",
            "The exhaustive transition suite includes growth, shrinkage, equal populations, empty supports with k=0, and k equal to population size.",
            "The compressed no-hit test constructs a huge interval sample without enumerating its members.",
            "These executable checks complement, but do not replace, the mathematical proofs.",
        ],
    }
    (RESULTS / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    if KERNEL_ROWS:
        with (RESULTS / "exact_transition_checks.csv").open("w", newline="") as file:
            writer = csv.DictWriter(file, fieldnames=list(KERNEL_ROWS[0]))
            writer.writeheader()
            writer.writerows(KERNEL_ROWS)
    print(json.dumps(report, indent=2))
    return 0 if outcome.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
