"""Oracle, persistence, metadata, boundary, and complexity regression tests."""
from __future__ import annotations

from collections import Counter
from dataclasses import asdict
import json
from pathlib import Path
import random
import sys
import time
import unittest

from prefixfold import PrefixFold, Version


CHECKS = Counter()


def inspect(test: unittest.TestCase, version: Version, expected: set[int]) -> None:
    values = list(version.values())
    test.assertEqual(values, sorted(expected))
    test.assertEqual(version.size, len(expected))
    CHECKS["version_oracle_checks"] += 1
    wanted = Counter(version.manager.width - (a ^ b).bit_length()
                     for a, b in zip(values, values[1:]))

    def walk(t):
        if t is None:
            return Counter(), 0, 0, 0
        left, lh, lt, ld = walk(t.left)
        right, rh, rt, rd = walk(t.right)
        test.assertLessEqual(abs(lh - rh), 1)
        test.assertEqual(t.height, 1 + max(lh, rh))
        test.assertEqual(t.total, lt + rt + t.multiplicity)
        test.assertEqual(t.distinct, 1 + ld + rd)
        test.assertGreater(t.multiplicity, 0)
        if t.left:
            test.assertLess(t.left.maximum, t.depth)
        if t.right:
            test.assertGreater(t.right.minimum, t.depth)
        result = left + right
        result[t.depth] += t.multiplicity
        test.assertEqual(t.minimum, min(result))
        test.assertEqual(t.maximum, max(result))
        return result, t.height, t.total, t.distinct

    got, _, _, _ = walk(version.profile)
    test.assertEqual(got, wanted)
    CHECKS["profile_oracle_checks"] += 1


class PrefixFoldTests(unittest.TestCase):
    def test_all_small_sets_transforms_and_future_edits(self):
        # 256 sets, all 32 maps on the three-bit universe, and edits after folds.
        for subset in range(256):
            m = PrefixFold(3)
            expected = {x for x in range(8) if (subset >> x) & 1}
            original = m.empty
            for x in sorted(expected, reverse=True):
                original = original.add(x)
            inspect(self, original, expected)
            for keep in range(4):
                for constant in range(8):
                    projected = {(x & m.mask(keep)) ^ constant for x in expected}
                    v = original.transform(keep, constant)
                    inspect(self, v, projected)
                    for x in range(8):
                        self.assertEqual(x in v, x in projected)
                        CHECKS["membership_oracle_checks"] += 1
                    self.assertEqual(original.size, len(expected))
                    CHECKS["small_transform_cases"] += 1
                    if constant == 0:
                        for x in range(8):
                            inspect(self, v.add(x), projected | {x})
                            inspect(self, v.discard(x), projected - {x})
                            CHECKS["post_projection_point_edits"] += 2

    def test_monoid_composition_all_tags(self):
        for width in range(1, 5):
            m = PrefixFold(width)
            universe = range(1 << width)
            for k1 in range(width + 1):
                for c1 in universe:
                    for k2 in range(width + 1):
                        for c2 in universe:
                            k = min(k1, k2)
                            c = (c1 & m.mask(k2)) ^ c2
                            for x in universe:
                                lhs = (((x & m.mask(k1)) ^ c1) & m.mask(k2)) ^ c2
                                self.assertEqual(lhs, (x & m.mask(k)) ^ c)
                                CHECKS["composition_scalar_cases"] += 1

    def test_random_branching_histories(self):
        randomizer = random.Random(20261203)
        for width in (1, 3, 8, 31, 63, 64, 65, 127, 128, 257):
            m = PrefixFold(width)
            versions = [(m.empty, set())]
            for step in range(1600):
                previous, oracle = versions[randomizer.randrange(len(versions))]
                operation = randomizer.randrange(6)
                key = randomizer.getrandbits(width)
                if operation < 2:
                    changed, expected = previous.add(key), oracle | {key}
                elif operation == 2:
                    if oracle and randomizer.randrange(2):
                        key = randomizer.choice(sorted(oracle))
                    changed, expected = previous.discard(key), oracle - {key}
                elif operation == 3:
                    keep = randomizer.randrange(width + 1)
                    changed = previous.round(keep)
                    expected = {x & m.mask(keep) for x in oracle}
                elif operation == 4:
                    changed = previous.xor(key)
                    expected = {x ^ key for x in oracle}
                else:
                    keep = randomizer.randrange(width + 1)
                    changed = previous.transform(keep, key)
                    expected = {(x & m.mask(keep)) ^ key for x in oracle}
                inspect(self, changed, expected)
                if step % 37 == 0:
                    for old, old_expected in randomizer.sample(versions, min(10, len(versions))):
                        inspect(self, old, old_expected)
                versions.append((changed, expected))
                CHECKS["random_history_operations"] += 1

    def test_lazy_views_and_no_scan(self):
        m = PrefixFold(16)
        v = m.empty
        for x in range(0, 2048, 3):
            v = v.add(x)
        original = set(v.values())
        m.reset_counters()
        lazy = v.view(12, 0x2345).view(10, 0x5678).view(16, 0x1111)
        self.assertEqual(m.counters.trie_exposures, 0)
        self.assertEqual(m.counters.profile_visits, 0)
        self.assertEqual(m.counters.trie_allocations, 0)
        self.assertEqual(m.counters.profile_allocations, 0)
        expected = {((((x & m.mask(12)) ^ 0x2345) & m.mask(10)) ^ 0x5678) ^ 0x1111 for x in original}
        self.assertEqual(lazy.size, len(expected))
        self.assertEqual(set(lazy.values()), expected)
        inspect(self, lazy.freeze(), expected)
        inspect(self, lazy.add(0x4321), expected | {0x4321})
        sample = next(iter(expected))
        inspect(self, lazy.discard(sample), expected - {sample})
        m.reset_counters()
        folded = v.round(10)
        self.assertEqual(m.counters.trie_exposures, 0)
        self.assertEqual(m.counters.key_comparisons, 0)
        self.assertEqual(m.counters.trie_allocations, 0)
        self.assertLessEqual(m.counters.profile_visits, 8 * (1 + v.profile.height))
        CHECKS["no_scan_counted_projection"] += 1
        inspect(self, folded, {x & m.mask(10) for x in original})

    def test_precision_queries(self):
        randomizer = random.Random(913)
        for width in (3, 17, 64, 257):
            m = PrefixFold(width)
            v = m.empty
            oracle = set()
            for _ in range(300):
                x = randomizer.getrandbits(width)
                oracle.add(x)
                v = v.add(x)
            curve = [len({x & m.mask(d) for x in oracle}) for d in range(width + 1)]
            self.assertEqual([v.prefix_count(d) for d in range(width + 1)], curve)
            for target in range(1, len(oracle) + 1):
                self.assertEqual(v.prefix_for_count(target), next(d for d, n in enumerate(curve) if n >= target))
                CHECKS["precision_selection_checks"] += 1
                finest = max(d for d, n in enumerate(curve) if n <= target)
                budgeted = v.coarsen_to_budget(target)
                inspect(self, budgeted, {x & m.mask(finest) for x in oracle})
                CHECKS["coarsening_budget_checks"] += 1

    def test_profile_cutoff_all_prefixes(self):
        randomizer = random.Random(411)
        m = PrefixFold(512)
        order = list(range(512))
        randomizer.shuffle(order)
        root = None
        for depth in order:
            root = m._change(root, depth, 1 + depth % 7)
        expected_total = 0
        for cutoff in range(513):
            restricted = m._take_less(root, cutoff)
            got = restricted.total if restricted else 0
            self.assertEqual(got, expected_total)
            def check(t):
                if not t:
                    return 0
                l, r = check(t.left), check(t.right)
                self.assertLessEqual(abs(l-r), 1)
                self.assertEqual(t.height, max(l,r)+1)
                return t.height
            check(restricted)
            expected_total += 1 + cutoff % 7
            CHECKS["avl_cutoff_cases"] += 1

    def test_set_algebra_fallbacks(self):
        randomizer = random.Random(14)
        for _ in range(100):
            m = PrefixFold(8)
            a = {randomizer.randrange(256) for _ in range(35)}
            b = {randomizer.randrange(256) for _ in range(35)}
            av, bv = m.empty, m.empty
            for x in a:
                av = av.add(x)
            for x in b:
                bv = bv.add(x)
            inspect(self, av.union(bv), a | b)
            inspect(self, av.intersection(bv), a & b)
            inspect(self, av.difference(bv), a - b)
            inspect(self, av.symmetric_difference(bv), a ^ b)

    def test_invalid_input_noops_and_manager_boundaries(self):
        with self.assertRaises(ValueError):
            PrefixFold(0)
        m = PrefixFold(4)
        v = m.empty.add(3)
        self.assertIs(v.add(3), v)
        self.assertIs(v.discard(4), v)
        self.assertIs(v.xor(0), v)
        for bad in (-1, 16, True):
            with self.assertRaises(ValueError):
                v.add(bad)
        for bad in (-1, 5, True):
            with self.assertRaises(ValueError):
                v.round(bad)
        with self.assertRaises(ValueError):
            v.union(PrefixFold(4).empty)
        with self.assertRaises(ValueError):
            v.prefix_for_count(2)
        with self.assertRaises(ValueError):
            v.coarsen_to_budget(0)
        self.assertEqual(m.empty.coarsen_to_budget(0).size, 0)


if __name__ == "__main__":
    destination = Path(sys.argv[1]) if len(sys.argv) > 1 else None
    started = time.perf_counter()
    result = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(PrefixFoldTests))
    report = {"suite": "Python prefix-XOR specification", "tests": result.testsRun,
              "failures": len(result.failures), "errors": len(result.errors),
              "elapsed_seconds": time.perf_counter()-started, "cases": dict(CHECKS)}
    if destination:
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    sys.exit(0 if result.wasSuccessful() else 1)
