"""Independent deterministic and seeded differential tests.

Run: python3 code/test_contextdelta.py --output results/validation.json
The dense oracle never reads a tree summary or a canonical node identifier.
"""

from __future__ import annotations

import argparse
import bisect
from dataclasses import FrozenInstanceError
import json
import math
from pathlib import Path
import random
import time
import unittest

from contextdelta import ContextArena, MealyMachine, QueryStats, Version, quote_machine
from dense_oracle import compare as dense_compare


COUNTERS = {"randomized_comparisons": 0, "randomized_versions": 0,
            "rank_checks": 0, "select_checks": 0,
            "report_checks": 0, "runs_checks": 0,
            "initial_context_pairs_checked": 0}


class ContextDeltaTests(unittest.TestCase):
    def check_comparison(self, arena, va, vb, a, b, p=0, q=0,
                         all_ranks=True, all_selects=True):
        machine = arena.machine
        expected, final_a, final_b = dense_compare(
            machine.transitions, machine.outputs, a, b, p, q)
        actual = arena.prepare(va, vb, p, q)
        self.assertEqual(actual.count, len(expected))
        self.assertEqual(actual.final_left_state, final_a)
        self.assertEqual(actual.final_right_state, final_b)
        self.assertEqual(arena.final_state(va, p), final_a)
        self.assertEqual(arena.final_state(vb, q), final_b)
        self.assertEqual(arena.source_equal(va, vb), a == b)
        self.assertEqual(actual.report(), expected)
        COUNTERS["report_checks"] += 1
        expected_runs = []
        for position in expected:
            if expected_runs and expected_runs[-1][1] == position:
                expected_runs[-1] = (expected_runs[-1][0], position + 1)
            else:
                expected_runs.append((position, position + 1))
        self.assertEqual(actual.runs(), expected_runs)
        self.assertEqual(actual.first(), expected[0] if expected else None)
        self.assertEqual(actual.range_count(len(a)//3, 2*len(a)//3),
                         sum(len(a)//3 <= i < 2*len(a)//3 for i in expected))
        COUNTERS["runs_checks"] += 1
        endpoints = range(len(a) + 1) if all_ranks else sorted({0, len(a), len(a)//2})
        height = math.ceil(math.log2(max(1, len(a))))
        for end in endpoints:
            stats = QueryStats()
            self.assertEqual(actual.rank(end, stats), bisect.bisect_left(expected, end))
            self.assertLessEqual(stats.node_visits, height + 2)
            COUNTERS["rank_checks"] += 1
        selected = range(len(expected)) if all_selects else sorted(
            {0, len(expected)//2, len(expected)-1} if expected else set())
        for j in selected:
            stats = QueryStats()
            self.assertEqual(actual.select(j, stats), expected[j])
            self.assertLessEqual(stats.node_visits, height + 2)
            COUNTERS["select_checks"] += 1
        source_k = sum(x != y for x, y in zip(a, b))
        self.assertEqual(actual.stats.unequal_leaves, source_k)
        if source_k == 0:
            self.assertEqual(actual.stats.pair_visits, 1)
        else:
            # Every expanded node lies above a source mismatch. This loose
            # finite-size bound is checked; the tighter entropy bound is proved
            # in the paper rather than inferred from these tests.
            self.assertLessEqual(actual.stats.pair_visits, 1 + 2*source_k*height)
        return actual

    def test_empty_versions(self):
        arena = ContextArena(quote_machine())
        a, b = arena.build([]), arena.build(())
        self.assertEqual(a.root, b.root)
        result = self.check_comparison(arena, a, b, [], [], 0, 1)
        self.assertEqual(result.final_left_state, 0)
        self.assertEqual(result.final_right_state, 1)
        with self.assertRaises(IndexError):
            result.select(0)
        with self.assertRaises(IndexError):
            arena.update(a, 0, 0)

    def test_single_state_machine(self):
        arena = ContextArena(MealyMachine(((0, 0, 0),), (("red", "blue", "red"),)))
        a = [0, 1, 2, 0, 1]
        b = [2, 2, 0, 1, 1]
        self.check_comparison(arena, arena.build(a), arena.build(b), a, b)

    def test_source_difference_with_equal_output(self):
        arena = ContextArena(MealyMachine(((0, 0),), ((0, 0),)))
        a, b = [0] * 17, [1] * 17
        result = self.check_comparison(arena, arena.build(a), arena.build(b), a, b)
        self.assertEqual(result.count, 0)
        self.assertEqual(result.stats.unequal_leaves, 17)

    def test_same_content_independent_builds(self):
        arena = ContextArena(quote_machine())
        a = [((i*i + 7*i) >> 2) & 1 for i in range(53)]
        first = arena.build(a)
        before = arena.allocation_stats()["nodes"]
        second = arena.build(list(a))
        self.assertEqual(first.root, second.root)
        self.assertEqual(before, arena.allocation_stats()["nodes"])
        self.check_comparison(arena, first, second, a, a, 0, 1)

    def test_cancelled_and_reordered_edits(self):
        arena = ContextArena(quote_machine())
        a = [0] * 65
        base = arena.build(a)
        left = arena.update(arena.update(base, 3, 1), 51, 1)
        right = arena.update(arena.update(base, 51, 1), 3, 1)
        self.assertEqual(left.root, right.root)
        restored = arena.update(arena.update(left, 3, 0), 51, 0)
        self.assertEqual(restored.root, base.root)
        self.assertEqual(arena.update(base, 12, 0).root, base.root)
        self.check_comparison(arena, base, restored, a, a)
        changed = list(a)
        changed[3] = changed[51] = 1
        self.check_comparison(arena, left, right, changed, changed, 1, 0)

    def test_branches_preserve_old_versions(self):
        arena = ContextArena(quote_machine())
        a = [0, 1, 0, 1, 1, 0, 0]
        base = arena.build(a)
        branch_a = arena.update(base, 0, 1)
        branch_b = arena.update(base, 6, 1)
        expected_a, expected_b = list(a), list(a)
        expected_a[0] = expected_b[6] = 1
        self.assertEqual(arena.tokens(base), tuple(a))
        self.assertEqual(arena.tokens(branch_a), tuple(expected_a))
        self.assertEqual(arena.tokens(branch_b), tuple(expected_b))
        self.check_comparison(arena, branch_a, branch_b, expected_a, expected_b)

    def test_all_context_pairs(self):
        machine = MealyMachine(((1, 2), (2, 3), (3, 0), (0, 1)),
                               (("a", "b"), ("b", "c"), ("a", "c"), ("d", "a")))
        arena = ContextArena(machine)
        a = [0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1]
        version = arena.build(a)
        for p in range(4):
            for q in range(4):
                self.check_comparison(arena, version, version, a, a, p, q)
                COUNTERS["initial_context_pairs_checked"] += 1

    def test_one_quote_global_output_change(self):
        for exponent in range(1, 15):
            n = 1 << exponent
            arena = ContextArena(quote_machine())
            a, b = [0] * n, [1] + [0] * (n - 1)
            base = arena.build(a)
            changed = arena.update(base, 0, 1)
            result = self.check_comparison(arena, base, changed, a, b,
                                           all_ranks=False, all_selects=False)
            self.assertEqual(result.count, n - 1)
            self.assertEqual(result.stats.pair_visits, 2 * exponent + 1)
            same = arena.prepare(base, base, 0, 1)
            self.assertEqual(same.count, n)
            self.assertEqual(same.stats.pair_visits, 1)

    def test_exact_output_label_equality(self):
        # Deliberate hash collisions among distinct finite output labels do not
        # make outputs equal. Output labels are compared directly, never hashed.
        class Label:
            def __init__(self, value): self.value = value
            def __hash__(self): return 0
            def __eq__(self, other):
                return isinstance(other, Label) and self.value == other.value
        machine = MealyMachine(((0, 0), (1, 1)),
                               ((Label(0), Label(1)), (Label(1), Label(0))))
        arena = ContextArena(machine)
        a = [0, 1] * 7
        version = arena.build(a)
        self.check_comparison(arena, version, version, a, a, 0, 1)

    def test_deliberately_colliding_intern_keys(self):
        # Replace only the dictionary key adapter, making all legitimate
        # source keys share one hash while preserving Python's equality/hash
        # contract. This deliberately makes interning slow, never incorrect.
        class Key:
            def __init__(self, value): self.value = value
            def __hash__(self): return 0
            def __eq__(self, other):
                return isinstance(other, Key) and self.value == other.value
        class CollisionDict(dict):
            def get(self, key, default=None):
                return super().get(Key(key), default)
            def __setitem__(self, key, value):
                return super().__setitem__(Key(key), value)
        arena = ContextArena(quote_machine())
        arena._leaves = CollisionDict()
        arena._branches = CollisionDict()
        a = [0, 1, 0, 0, 1, 1, 0] * 3
        first, same = arena.build(a), arena.build(list(a))
        self.assertEqual(first.root, same.root)
        b = list(a)
        b[4] = 0
        changed = arena.update(first, 4, 0)
        self.assertNotEqual(first.root, changed.root)
        self.check_comparison(arena, first, changed, a, b, 0, 1)

    def test_equal_output_totals_but_dense_disagreement(self):
        # Tokens M,Q,a,b. M is neutral; Q toggles state. On a,b the outputs
        # alternate and swap when the entering state changes. Each execution
        # emits exactly m ones, but the suffix outputs disagree everywhere.
        machine = MealyMachine(((0, 1, 0, 0), (1, 0, 1, 1)),
                               ((0, 0, 1, 0), (0, 0, 0, 1)))
        arena = ContextArena(machine)
        m = 257
        a, b = [0] + [2, 3]*m, [1] + [2, 3]*m
        left, right = arena.build(a), arena.build(b)
        view = self.check_comparison(arena, left, right, a, b,
                                    all_ranks=False, all_selects=False)
        self.assertEqual(view.count, 2*m)
        self.assertEqual(view.runs(), [(1, 2*m+1)])
        self.assertEqual(view.final_left_state, 0)
        self.assertEqual(view.final_right_state, 1)

    def test_run_compression(self):
        arena = ContextArena(quote_machine())
        n = 1 << 15
        base = arena.build([0] * n)
        all_changed = arena.prepare(base, base, 0, 1)
        stats = QueryStats()
        self.assertEqual(all_changed.runs(stats), [(0, n)])
        self.assertEqual(stats.node_visits, 1)
        changed = arena.update(base, 0, 1)
        view = arena.prepare(base, changed)
        stats = QueryStats()
        self.assertEqual(view.runs(stats), [(1, n)])
        self.assertLessEqual(stats.node_visits, 2*15+1)

    def test_fixed_policy_and_immutable_handles(self):
        machine = quote_machine()
        arena = ContextArena(machine)
        left = arena.build([0, 0, 0, 0])
        right = arena.update(left, 0, 1)
        view = arena.prepare(left, right)
        with self.assertRaises(AttributeError):
            arena.machine = MealyMachine(((0,),), ((0,),))
        with self.assertRaises(FrozenInstanceError):
            machine.transitions = ((0,),)
        with self.assertRaises(FrozenInstanceError):
            left.root = right.root
        with self.assertRaises(FrozenInstanceError):
            view.arena = ContextArena(machine)
        with self.assertRaises(FrozenInstanceError):
            view.final_left_state = 1
        with self.assertRaises(FrozenInstanceError):
            view.final_right_state = 0
        view.stats.pair_visits = 999  # observational counters are not policy
        self.assertEqual(view.count, 3)
        self.assertEqual(view.runs(), [(1, 4)])
        self.assertEqual(arena.final_state(left), 0)
        self.assertEqual(arena.final_state(right), 1)
        self.assertTrue(arena.source_equal(left, arena.build([0, 0, 0, 0])))
        self.assertFalse(arena.source_equal(left, right))

    def test_zero_disagreement_prefix_still_changes_future(self):
        arena = ContextArena(quote_machine())
        a, b = [0, 0, 0, 0], [0, 1, 0, 0]
        view = self.check_comparison(arena, arena.build(a), arena.build(b), a, b)
        # The left half has equal output but different exit states. It must
        # still supply those exit states to comparison of the shared right half.
        self.assertEqual(view.rank(2), 0)
        self.assertEqual(view.range_count(2, 4), 2)
        self.assertEqual(view.report(), [2, 3])
        self.assertEqual((view.final_left_state, view.final_right_state), (0, 1))

    def test_invalid_version_root_cannot_alias_nodes(self):
        arena = ContextArena(quote_machine())
        good = arena.build([0, 0, 1, 0])
        for root in (-1, len(arena._nodes), 10**9, 1.5, True):
            with self.assertRaises(ValueError):
                Version(arena, root)
        with self.assertRaises(ValueError):
            Version(object(), 0)
        with self.assertRaises(ValueError):
            arena.prepare(good, object())
        with self.assertRaises(ValueError):
            arena.source_equal(good, object())
        with self.assertRaises(ValueError):
            arena.final_state(object())
        # A valid internal node is a valid canonical word in the same arena.
        internal_id = arena._nodes[good.root].left
        short = Version(arena, internal_id)
        self.assertEqual(arena.tokens(short), (0, 0))
        self.assertTrue(arena.source_equal(short, arena.build([0, 0])))

    def test_invalid_arguments(self):
        arena = ContextArena(quote_machine())
        one, two = arena.build([0]), arena.build([0, 0])
        alien = ContextArena(quote_machine()).build([0])
        for call in (lambda: arena.build([2]), lambda: arena.build([-1]),
                     lambda: arena.prepare(one, two), lambda: arena.prepare(one, alien),
                     lambda: arena.prepare(one, one, 2), lambda: arena.update(alien, 0, 0),
                     lambda: arena.update(one, 0, -1)):
            with self.assertRaises(ValueError): call()
        result = arena.prepare(one, one)
        for call in (lambda: arena.update(one, 1, 0), lambda: arena.update(one, -1, 0),
                     lambda: result.rank(-1), lambda: result.rank(2),
                     lambda: result.select(0), lambda: result.select(-1),
                     lambda: result.range_count(1, 0)):
            with self.assertRaises(IndexError): call()
        with self.assertRaises(ValueError):
            MealyMachine((), ())
        with self.assertRaises(ValueError):
            MealyMachine(((1,),), ((0,),))

    def test_seeded_randomized_branches(self):
        rng = random.Random(20261203)
        for trial in range(80):
            states, alphabet = rng.randint(1, 6), rng.randint(2, 5)
            output_alphabet = rng.randint(1, 6)
            machine = MealyMachine(
                tuple(tuple(rng.randrange(states) for _ in range(alphabet))
                      for _ in range(states)),
                tuple(tuple(rng.randrange(output_alphabet) for _ in range(alphabet))
                      for _ in range(states)))
            arena = ContextArena(machine)
            n = rng.choice([1, 2, 3, 5, 7, 8, 13, 16, 31, 32, 47, 64, 79])
            a = [rng.randrange(alphabet) for _ in range(n)]
            versions = [(arena.build(a), a)]
            for _ in range(70):
                old, old_word = rng.choice(versions)
                at, token = rng.randrange(n), rng.randrange(alphabet)
                word = list(old_word)
                word[at] = token
                versions.append((arena.update(old, at, token), word))
                COUNTERS["randomized_versions"] += 1
            for _ in range(100):
                va, a = rng.choice(versions)
                vb, b = rng.choice(versions)
                self.check_comparison(arena, va, vb, a, b,
                                      rng.randrange(states), rng.randrange(states),
                                      all_ranks=True, all_selects=True)
                COUNTERS["randomized_comparisons"] += 1


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    began = time.perf_counter()
    result = unittest.TextTestRunner(verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(ContextDeltaTests))
    summary = {"passed": result.wasSuccessful(), "tests_run": result.testsRun,
               "failures": len(result.failures), "errors": len(result.errors),
               "elapsed_seconds": time.perf_counter() - began,
               "random_seed": 20261203, **COUNTERS}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
