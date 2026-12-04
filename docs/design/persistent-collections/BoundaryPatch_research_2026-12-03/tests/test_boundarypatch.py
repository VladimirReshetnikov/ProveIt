"""Exact differential tests against independent materialized arrays."""
from __future__ import annotations

import itertools
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from boundarypatch import Baseline, Version, naive_runs
import boundary_avl as masks
import value_tree


class BoundaryPatchTests(unittest.TestCase):
    def check_version(self, version: Version, expected: list[int]) -> None:
        self.assertEqual(version.materialize(), expected)
        dirty = [x != b for x, b in zip(expected, version.baseline.values)]
        positions = [i for i, changed in enumerate(dirty) if changed]
        runs = naive_runs(dirty)
        self.assertEqual(version.dirty_count, len(positions))
        self.assertEqual(version.dirty_run_count, len(runs))
        self.assertEqual(list(version.dirty_runs()), runs)
        for j, run in enumerate(runs):
            self.assertEqual(version.select_dirty_run(j), run)
        n = len(expected)
        probes = range(n + 1) if n < 12 else sorted({0, 1, n // 3, n // 2, n - 1, n})
        for p in probes:
            self.assertEqual(version.dirty_rank(p), sum(dirty[:p]))
            if p < n:
                self.assertEqual(version.at(p), expected[p])
                self.assertEqual(version.is_dirty(p), dirty[p])
        ranks = range(len(positions)) if n < 12 else sorted({0, len(positions) // 2, len(positions) - 1})
        for j in ranks:
            if positions:
                self.assertEqual(version.select_dirty(j), positions[j])
        masks.validate_mask(version.dirty)
        value_tree.validate(version.root, n)

    def test_exhaustive_small_paints_and_restores(self) -> None:
        # All 31 binary baselines of lengths 0..4, all ternary current states,
        # every interval and every paint in {0,1,2}; old versions are rechecked.
        for n in range(5):
            for baseline_values in itertools.product(range(2), repeat=n):
                base = Baseline.build(baseline_values, alphabet_size=2)
                self.assertLessEqual(base.template_boundaries, max(0, 2 * (n - 1)))
                for current_values in itertools.product(range(3), repeat=n):
                    current = list(current_values)
                    v = base.initial()
                    for i, c in enumerate(current):
                        v = v.paint(i, i + 1, c)
                    self.check_version(v, current)
                    for l in range(n + 1):
                        for r in range(l, n + 1):
                            for c in range(3):
                                expected = current.copy()
                                expected[l:r] = [c] * (r - l)
                                self.check_version(v.paint(l, r, c), expected)
                            expected = current.copy()
                            expected[l:r] = baseline_values[l:r]
                            self.check_version(v.restore(l, r), expected)
                    self.check_version(v, current)

    def test_branching_paint_restore_copy(self) -> None:
        # 6,000 edits derived from arbitrary retained parents and copy sources.
        for n, seed in [(1, 17), (8, 29), (33, 41), (97, 53)]:
            rng = random.Random(seed)
            raw = [rng.randrange(7) - 3 for _ in range(n)]
            base = Baseline.build(raw)
            versions = [base.initial()]
            oracle = [raw.copy()]
            for _ in range(1500):
                parent = rng.randrange(len(versions))
                v, expected = versions[parent], oracle[parent].copy()
                l, r = sorted([rng.randrange(n + 1), rng.randrange(n + 1)])
                operation = rng.randrange(3)
                if operation == 0:
                    c = rng.randrange(11) - 5
                    new = v.paint(l, r, c)
                    expected[l:r] = [c] * (r - l)
                elif operation == 1:
                    new = v.restore(l, r)
                    expected[l:r] = raw[l:r]
                else:
                    donor = rng.randrange(len(versions))
                    new = v.copy_from(versions[donor], l, r)
                    expected[l:r] = oracle[donor][l:r]
                self.check_version(new, expected)
                versions.append(new)
                oracle.append(expected)
            # Re-read every retained historical version after later branches.
            for v, expected in zip(versions, oracle):
                self.check_version(v, expected)

    def test_equal_masks_do_not_mean_equal_values(self) -> None:
        base = Baseline.build([0, 1] * 50, alphabet_size=2)
        left = base.initial().paint(0, 100, 7)
        right = base.initial().paint(0, 100, 8)
        self.assertEqual(list(left.dirty_runs()), [(0, 100)])
        self.assertEqual(list(right.dirty_runs()), [(0, 100)])
        combined = left.copy_from(right, 13, 87)
        self.check_version(combined, [7] * 13 + [8] * 74 + [7] * 13)

    def test_templates_sharing_and_full_paint(self) -> None:
        n = 4096
        base = Baseline.build([i % 2 for i in range(n)], alphabet_size=2)
        token = base.paint_token(0)
        stats = masks.Stats()
        value_tree.reset_counters()
        result = base.initial().paint_with(0, n, token, stats)
        self.assertIs(result.dirty, token.mask)
        self.assertIs(result.root, token.node)
        self.assertEqual((stats.visits, stats.allocations), (0, 0))
        self.assertEqual(value_tree.counters()["allocations"], 0)
        self.assertEqual(result.dirty_run_count, n // 2)
        self.assertEqual(base.template_boundaries, 2 * (n - 1))
        clean = result.restore(0, n)
        self.assertEqual(clean.dirty_count, 0)
        self.assertIs(clean.root, value_tree.BASE)
        self.check_version(result, [0] * n)

    def test_validation_and_rebase_boundaries(self) -> None:
        base = Baseline.build([3, -10, 3, 99])
        v = base.initial().paint(1, 3, 77)
        v.validate()
        rebased = v.rebase()
        self.check_version(rebased, [3, 77, 77, 99])
        self.assertEqual(rebased.dirty_count, 0)
        with self.assertRaises(ValueError):
            v.copy_from(rebased, 0, 4)
        with self.assertRaises(ValueError):
            v.paint_with(0, 4, rebased.baseline.paint_token(5))
        for l, r in [(-1, 1), (2, 1), (0, 5)]:
            with self.assertRaises(IndexError):
                v.paint(l, r, 0)
        for index in [-1, 4]:
            with self.assertRaises(IndexError):
                v.at(index)
        with self.assertRaises(IndexError):
            v.select_dirty(v.dirty_count)
        with self.assertRaises(IndexError):
            v.select_dirty_run(v.dirty_run_count)
        self.assertIs(v.fork(), v)
        self.assertIs(v.paint(2, 2, 0), v)


if __name__ == "__main__":
    unittest.main(verbosity=2)
