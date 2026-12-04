"""Independent exact-oracle and branching tests for the Turnover index.

Run: python3 code/test_turnover.py, from the package directory.
No correctness test uses floating-point scores or tolerances.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import platform
import random
import sys
import time
import unittest

from turnover import AllAffine, Assign, RangeAffine, Version, iter_items

ROOT = Path(__file__).resolve().parents[1]
SEED = 2026120317
COUNTS = Counter()


def oracle_apply(values, operations):
    result = dict(values)
    for operation in operations:
        if isinstance(operation, Assign):
            if operation.key not in result:
                raise KeyError(operation.key)
            result[operation.key] = operation.score
        else:
            for key, score in list(result.items()):
                if isinstance(operation, AllAffine) or operation.lo <= key < operation.hi:
                    result[key] = operation.a * score + operation.b
    return result


def oracle_selected(values, k):
    return {key for key in sorted(values, key=lambda key: (values[key], key))[:k]}


class TurnoverTests(unittest.TestCase):
    def assert_version(self, version, values):
        version.check_invariants()
        self.assertEqual(version.materialize(), values)
        chosen = oracle_selected(values, version.k)
        expected = [(key, values[key]) for key in sorted(chosen)]
        self.assertEqual(list(version.selected_items()), expected)
        self.assertEqual(list(iter_items(version.selected_handle())), expected)
        for rank, pair in enumerate(expected):
            self.assertEqual(version.selected_at(rank), pair)
        for key in sorted(values):
            self.assertEqual(version.get(key), values[key])
            self.assertEqual(version.contains_selected(key), key in chosen)
            self.assertEqual(version.selected_rank(key), sum(i < key for i in chosen))
        COUNTS["full_exact_version_checks"] += 1

    def assert_result(self, parent, old, operations):
        result = parent.transaction(operations)
        new = oracle_apply(old, operations)
        before = oracle_selected(old, parent.k)
        after = oracle_selected(new, parent.k)
        self.assertEqual(set(result.entered), after - before)
        self.assertEqual(set(result.exited), before - after)
        self.assertEqual(len(result.entered), len(set(result.entered)))
        self.assertEqual(len(result.exited), len(set(result.exited)))
        self.assertEqual(len(result.entered), len(result.exited))
        self.assertEqual(result.stats.swaps, len(before - after))
        self.assert_version(result.version, new)
        self.assertEqual(parent.materialize(), old)
        COUNTS["transaction_oracle_checks"] += 1
        COUNTS["verified_exchanges"] += result.stats.swaps
        return result.version, new, result

    def test_01_empty_and_boundary_cardinalities(self):
        empty = Version.build({}, 0)
        self.assert_version(empty, {})
        self.assertIs(empty.fork(), empty)
        self.assert_result(empty, {}, [AllAffine(3, 7), RangeAffine(0, 10, 2, -4)])
        for k in (0, 1, 5):
            values = {i: F(i - 2, 3) for i in range(5)}
            version = Version.build(values, k)
            self.assert_result(version, values, [RangeAffine(1, 5, 2, -4), Assign(0, 9)])

    def test_02_tie_breaking_and_non_strict_rejection(self):
        values = {9: F(0), 3: F(0), 21: F(1), -7: F(1), 4: F(2)}
        version = Version.build(values, 3)
        self.assertEqual(set(dict(version.selected_items())), {9, 3, -7})
        version, values, _ = self.assert_result(version, values, [Assign(21, 0)])
        version, values, _ = self.assert_result(version, values, [RangeAffine(-7, 22, 3, 1)])
        self.assert_result(version, values, [RangeAffine(-7, 5, 1, -1)])
        for a in (0, -1, F(-1, 7)):
            with self.assertRaises(ValueError):
                RangeAffine(0, 5, a, 0)
            with self.assertRaises(ValueError):
                AllAffine(a, 0)

    def test_03_exhaustive_tiny_instances(self):
        actions = ((1, -1), (1, 0), (1, 1), (2, 0), (F(1, 2), 0))
        for raw in product((-1, 0, 1), repeat=3):
            values = {i: F(value) for i, value in enumerate(raw)}
            for k in range(4):
                version = Version.build(values, k)
                for lo in range(3):
                    for hi in range(lo + 1, 4):
                        for a, b in actions:
                            self.assert_result(version, values, [RangeAffine(lo, hi, a, b)])
                            COUNTS["exhaustive_transactions"] += 1

    def test_04_random_branching_exact_rationals(self):
        rng = random.Random(SEED)
        cases = ((1, 0), (1, 1), (7, 3), (13, 0), (13, 13),
                 (31, 12), (45, 44), (64, 32), (97, 24), (127, 63))
        for n, k in cases:
            keys = tuple(3 * i - n for i in range(n))
            values = {key: F(rng.randint(-8, 8), rng.randint(1, 5)) for key in keys}
            history = [(Version.build(values, k), values)]
            for step in range(250):
                parent, before = rng.choice(history)
                operations = []
                for _ in range(rng.randint(1, 5)):
                    mode = rng.randrange(6)
                    if mode == 0:
                        operations.append(Assign(rng.choice(keys), F(rng.randint(-12, 12), rng.randint(1, 7))))
                    elif mode == 1:
                        operations.append(AllAffine(rng.choice((F(1, 2), F(3, 2), F(2))), rng.randint(-3, 3)))
                    else:
                        lo, hi = sorted((rng.randint(keys[0] - 1, keys[-1] + 1),
                                         rng.randint(keys[0] - 1, keys[-1] + 1)))
                        operations.append(RangeAffine(lo, hi,
                            rng.choice((F(1, 2), F(1), F(3, 2), F(2))), rng.randint(-5, 5)))
                child, after, _ = self.assert_result(parent, before, operations)
                history.append((child, after))
                if len(history) > 40:
                    del history[rng.randrange(1, len(history) - 1)]
                for old_version, old_values in rng.sample(history, min(3, len(history))):
                    self.assertEqual(old_version.materialize(), old_values)
                    COUNTS["historical_preservation_checks"] += 1
                COUNTS["random_branch_transactions"] += 1

    def test_05_transaction_cancellation(self):
        n, k = 1024, 512
        values = {i: F(i >= k) for i in range(n)}
        version = Version.build(values, k)
        operations = (RangeAffine(k, n, 1, -2), RangeAffine(k, n, 1, 2))
        result = version.transaction(operations)
        self.assertEqual(result.stats.swaps, 0)
        self.assertEqual(result.entered, ())
        self.assertEqual(result.exited, ())
        self.assertEqual(result.version.materialize(), values)
        first = version.transaction(operations[:1])
        second = first.version.transaction(operations[1:])
        self.assertEqual(first.stats.swaps, k)
        self.assertEqual(second.stats.swaps, k)
        self.assertLess(result.stats.allocated_nodes, 10)
        COUNTS["cancelled_intermediate_exchanges_avoided"] += 2 * k

    def test_06_whole_universe_is_constant_structural_work(self):
        for n in (1, 8, 128, 2048, 16384):
            values = {i: F((i * 31) % (n + 1), 7) for i in range(n)}
            version = Version.build(values, n // 3)
            result = version.transform_all(F(7, 3), F(-4, 11))
            self.assertEqual(result.stats.swaps, 0)
            self.assertLessEqual(result.stats.allocated_nodes, 2)
            self.assertEqual(result.stats.node_visits, 0)
            self.assertEqual(set(dict(version.selected_items())), set(dict(result.version.selected_items())))
            result.version.check_invariants()
            range_result = version.affine(0, n, F(7, 3), F(-4, 11))
            self.assertLessEqual(range_result.stats.allocated_nodes, 2)
            self.assertLessEqual(range_result.stats.node_visits, 2)
            self.assertEqual(result.version.materialize(), range_result.version.materialize())

    def test_07_large_range_without_turnover(self):
        for n in (128, 512, 2048, 8192):
            values = {i: F(-10000 - i if i % 4 == 0 else 10000 + i) for i in range(n)}
            version = Version.build(values, n // 4)
            operation = RangeAffine(n // 4, 3 * n // 4, 1, 1)
            result = version.transaction((operation,))
            self.assertEqual(result.stats.swaps, 0)
            self.assertLessEqual(result.stats.node_visits, 16 * n.bit_length())
            self.assertEqual(result.version.materialize(), oracle_apply(values, (operation,)))
            result.version.check_invariants()

    def test_08_every_swap_is_a_final_change(self):
        n, k = 256, 128
        values = {i: F(i >= k) for i in range(n)}
        version = Version.build(values, k)
        child, _, result = self.assert_result(version, values, [RangeAffine(k, n, 1, -2)])
        self.assertEqual(result.stats.swaps, k)
        self.assertEqual(set(result.entered), set(range(k, n)))
        self.assertEqual(set(result.exited), set(range(k)))
        child.check_invariants()

    def test_09_affine_composition_and_assignment_under_tags(self):
        values = {i: F(i - 15, 11) for i in range(32)}
        version = Version.build(values, 17)
        operations = (AllAffine(2, 3), AllAffine(3, 5))
        tagged, after, _ = self.assert_result(version, values, operations)
        self.assertEqual(after, {i: 6 * x + 14 for i, x in values.items()})
        self.assert_result(tagged, after, [Assign(25, -100), RangeAffine(3, 29, F(2, 7), -1)])

    def test_10_invalid_inputs_and_atomic_failure(self):
        for values, k in (({}, 1), ({1: 0}, -1), ({1: 0}, 2)):
            with self.assertRaises(ValueError):
                Version.build(values, k)
        with self.assertRaises(ValueError):
            Version.build(((1, 0), (1, 2)), 1)
        with self.assertRaises(TypeError):
            Version.build({1: 0.5}, 1)
        with self.assertRaises(TypeError):
            Assign(1, 0.5)
        with self.assertRaises(TypeError):
            RangeAffine(0, 1, 0.5, 0)
        with self.assertRaises(ValueError):
            RangeAffine(3, 2, 1, 0)
        version = Version.build({0: F(1), 2: F(2)}, 1)
        with self.assertRaises(KeyError):
            version.transaction((AllAffine(2, 7), Assign(1, 0)))
        self.assertEqual(version.materialize(), {0: F(1), 2: F(2)})
        with self.assertRaises(KeyError):
            version.get(1)
        for rank in (-1, 1):
            with self.assertRaises(IndexError):
                version.selected_at(rank)
        self.assertEqual(version.transaction(()).stats.swaps, 0)

    def test_11_optional_linear_dense_fallback(self):
        rng = random.Random(SEED + 17)
        for n in (8, 31, 128, 1024):
            k = n // 2
            values = {i: F(i >= k) for i in range(n)}
            version = Version.build(values, k)
            operations = (RangeAffine(k, n, 1, -2),)
            result = version.transaction(operations, dense_fallback=True)
            expected = oracle_apply(values, operations)
            self.assert_version(result.version, expected)
            before, after = oracle_selected(values, k), oracle_selected(expected, k)
            self.assertEqual(set(result.entered), after - before)
            self.assertEqual(set(result.exited), before - after)
            self.assertEqual(len(result.entered), len(set(result.entered)))
            self.assertEqual(len(result.exited), len(set(result.exited)))
            self.assertEqual(result.stats.dense_rebuilds, 1)
            self.assertEqual(result.stats.dense_items, n)
            self.assertLessEqual(result.stats.dense_selection_comparisons, 60 * n)
            self.assertLessEqual(result.stats.allocated_nodes, 40 * n)
            COUNTS["dense_fallback_cases"] += 1
        for _ in range(120):
            n = rng.randint(8, 90)
            k = rng.randint(1, n - 1)
            values = {i: F(rng.randint(-9, 9), rng.randint(1, 4)) for i in range(n)}
            version = Version.build(values, k)
            operations = [RangeAffine(0, n // 2, rng.choice((F(1, 2), F(2))), rng.randint(-40, 40)),
                          Assign(rng.randrange(n), rng.randint(-20, 20))]
            result = version.transaction(operations, dense_fallback=True)
            expected = oracle_apply(values, operations)
            self.assert_version(result.version, expected)
            before, after = oracle_selected(values, k), oracle_selected(expected, k)
            self.assertEqual(set(result.entered), after - before)
            self.assertEqual(set(result.exited), before - after)
            COUNTS["dense_fallback_random_transactions"] += 1

    def test_12_adversarial_integer_hash_collisions(self):
        modulus = sys.hash_info.modulus
        pairs = [(i * modulus, F((i * 37) % 129, 7)) for i in range(129)]
        self.assertEqual({hash(key) for key, _ in pairs}, {0})
        version = Version.build(reversed(pairs), 43)
        values = dict(pairs)
        self.assert_version(version, values)
        self.assert_result(version, values,
            [RangeAffine(20 * modulus, 101 * modulus, F(2, 3), -1),
             Assign(87 * modulus, F(-7, 11))])
        with self.assertRaises(ValueError):
            Version.build(pairs + [pairs[73]], 43)
        COUNTS["adversarial_colliding_keys"] += len(pairs)


class Tee:
    def __init__(self, *streams):
        self.streams = streams
    def write(self, value):
        for stream in self.streams:
            stream.write(value)
            stream.flush()
    def flush(self):
        for stream in self.streams:
            stream.flush()


def main():
    results = ROOT / "results"
    results.mkdir(exist_ok=True)
    started = time.perf_counter()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TurnoverTests)
    with (results / "test_run.log").open("w", encoding="utf-8") as stream:
        result = unittest.TextTestRunner(stream=Tee(sys.stdout, stream), verbosity=2).run(suite)
    summary = {
        "suite": "exact persistent Turnover differential validation",
        "python": platform.python_version(), "seed": SEED,
        "tests_run": result.testsRun, "successful": result.wasSuccessful(),
        "failures": len(result.failures), "errors": len(result.errors),
        "elapsed_seconds": round(time.perf_counter() - started, 6),
        "coverage_counts": dict(sorted(COUNTS.items())),
        "scope": "Finite exact-rational checks and structural invariants; no formal proof or wall-clock speed claim.",
    }
    (results / "test_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
