"""Independent exact oracles for SpliceTrace.

Run with ``python -m unittest discover -s tests -v`` from the project root.
Small cases expand to ordinary Python lists; the oracles intentionally do not
use the run formulas, Fenwick algorithms, or bridge compiler under test.
The huge-universe cases instead use independently derived closed forms.
"""

from __future__ import annotations

import itertools
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from splicetrace.core import (  # noqa: E402
    Edit, History, Run, at, compile_bridge, counters, identity, iter_runs,
    length, reset_counters, reverse, transpose,
)
from splicetrace.analysis import (  # noqa: E402
    DisplacementIndex, PairIndex, compose_runs, invert_runs, validate_runs,
)
from splicetrace.api import compare_versions  # noqa: E402


def expanded(runs):
    return [run.start + run.step * j
            for run in runs for j in range(run.length)]


def pack(values):
    """Provide signed input runs; metric oracles never rely on this helper."""
    out = []
    i = 0
    while i < len(values):
        step = values[i + 1] - values[i] if i + 1 < len(values) else 1
        if step not in (-1, 1):
            step = 1
        j = i + 1
        while j < len(values) and values[j] - values[j - 1] == step:
            j += 1
        out.append(Run(values[i], j - i, step))
        i = j
    return tuple(out)


def list_reverse(values, l, r):
    return values[:l] + list(reversed(values[l:r])) + values[r:]


def list_transpose(values, l, m, r):
    return values[:l] + values[m:r] + values[l:m] + values[r:]


def lcs_dp(a, b):
    """The ordinary quadratic, two-string dynamic program."""
    table = [[0] * (len(b) + 1) for _ in range(len(a) + 1)]
    for i, x in enumerate(a, 1):
        for j, y in enumerate(b, 1):
            table[i][j] = (table[i - 1][j - 1] + 1 if x == y else
                           max(table[i - 1][j], table[i][j - 1]))
    return table[-1][-1]


def history_distance(a, b):
    """Find the shared ancestor using a dictionary, unlike the compiler."""
    distances = {}
    distance = 0
    while a is not None:
        distances[id(a)] = distance
        distance += 1
        a = a.parent
    distance = 0
    while id(b) not in distances:
        distance += 1
        b = b.parent
    return distance + distances[id(b)]


class ExactOracleMixin:
    def assert_rope(self, root, expected):
        self.assertEqual(length(root), len(expected))
        self.assertEqual(expanded(iter_runs(root)), expected)
        self.assertEqual([at(root, i) for i in range(len(expected))], expected)
        self.assert_avl(root)

    def assert_avl(self, root):
        """Inspect the public immutable tree without invoking its operations."""
        if root is None:
            return 0, 0
        if root.run is not None:
            self.assertIsNone(root.left)
            self.assertIsNone(root.right)
            self.assertEqual(root.size, root.run.length)
            self.assertEqual(root.height, 1)
            self.assertFalse(root.rev)
            return root.size, 1
        self.assertIsNotNone(root.left)
        self.assertIsNotNone(root.right)
        left_n, left_h = self.assert_avl(root.left)
        right_n, right_h = self.assert_avl(root.right)
        self.assertLessEqual(abs(left_h - right_h), 1)
        self.assertEqual(root.size, left_n + right_n)
        self.assertEqual(root.height, 1 + max(left_h, right_h))
        return root.size, root.height

    def assert_pair(self, index, permutation, check_histogram=True):
        n = len(permutation)
        expected_inv = sum(permutation[i] > permutation[j]
                           for i in range(n) for j in range(i + 1, n))
        displacement = [x - j for j, x in enumerate(permutation)]
        absolute = list(map(abs, displacement))
        self.assertEqual(index.kendall, expected_inv)
        self.assertEqual(index.lcs_length, lcs_dp(list(range(n)), permutation))
        self.assertEqual(index.ulam_distance, n - index.lcs_length)
        self.assertEqual(index.footrule, sum(absolute))
        self.assertEqual(index.squared_displacement, sum(x * x for x in displacement))
        self.assertEqual(index.hamming, sum(x != j for j, x in enumerate(permutation)))
        self.assertEqual(index.max_abs_displacement, max(absolute, default=0))
        self.assertEqual([index.map_b_to_a(j) for j in range(n)], permutation)
        inverse = [0] * n
        for j, x in enumerate(permutation):
            inverse[x] = j
        self.assertEqual([index.map_a_to_b(i) for i in range(n)], inverse)
        positions = [j for begin, end in index.lcs_witness for j in range(begin, end)]
        self.assertEqual(len(positions), index.lcs_length)
        self.assertTrue(all(0 <= j < n for j in positions))
        self.assertTrue(all(x < y for x, y in zip(positions, positions[1:])))
        selected = [permutation[j] for j in positions]
        self.assertTrue(all(x < y for x, y in zip(selected, selected[1:])))
        if check_histogram:
            for histogram, values in ((index.signed_displacements, displacement),
                                      (index.absolute_displacements, absolute)):
                self.assertEqual(histogram.total, n)
                for threshold in range(-n - 2, n + 3):
                    self.assertEqual(histogram.count_leq(threshold),
                                     sum(x <= threshold for x in values))
                self.assertEqual([histogram.kth(j) for j in range(n)], sorted(values))
                with self.assertRaises(IndexError):
                    histogram.kth(-1)
                with self.assertRaises(IndexError):
                    histogram.kth(n)


class RopeTests(ExactOracleMixin, unittest.TestCase):
    def test_all_small_reversals_and_transpositions_and_inverses(self):
        for n in range(8):
            initial = identity(n)
            original = list(range(n))
            for l in range(n + 1):
                for r in range(l, n + 1):
                    operation = Edit("reverse", l, r)
                    changed = operation.apply(initial)
                    self.assert_rope(changed, list_reverse(original, l, r))
                    self.assert_rope(operation.inverse().apply(changed), original)
                    self.assert_rope(initial, original)
            for l in range(n + 1):
                for m in range(l, n + 1):
                    for r in range(m, n + 1):
                        operation = Edit("transpose", l, r, m=m)
                        changed = operation.apply(initial)
                        self.assert_rope(changed, list_transpose(original, l, m, r))
                        self.assert_rope(operation.inverse().apply(changed), original)
                        self.assertEqual(operation.inverse().inverse(), operation)
                        self.assert_rope(initial, original)

    def test_branching_lazy_reversals_and_avl_invariants(self):
        rng = random.Random(818627)
        for n in (0, 1, 2, 7, 31):
            retained = [(identity(n), list(range(n)))]
            for _ in range(160):
                root, values = rng.choice(retained)
                if rng.randrange(2):
                    l, r = sorted(rng.choices(range(n + 1), k=2))
                    child = reverse(root, l, r)
                    expected = list_reverse(values, l, r)
                else:
                    l, m, r = sorted(rng.choices(range(n + 1), k=3))
                    child = transpose(root, l, m, r)
                    expected = list_transpose(values, l, m, r)
                retained.append((child, expected))
                self.assert_rope(child, expected)
                self.assert_rope(root, values)
                old_root, old_values = rng.choice(retained)
                self.assert_rope(old_root, old_values)
            for old_root, old_values in retained:
                self.assert_rope(old_root, old_values)

    def test_invalid_ranges_and_runs(self):
        with self.assertRaises(ValueError):
            identity(-1)
        for args in ((0, 0), (0, -1), (0, 1, 0), (0, 1, 2)):
            with self.assertRaises(ValueError):
                Run(*args)
        root = identity(5)
        for l, r in ((-1, 3), (3, 2), (0, 6)):
            with self.assertRaises(ValueError):
                reverse(root, l, r)
        for l, m, r in ((-1, 1, 3), (2, 1, 3), (0, 3, 2), (0, 2, 6)):
            with self.assertRaises(ValueError):
                transpose(root, l, m, r)
        for p in (-1, 5):
            with self.assertRaises(IndexError):
                at(root, p)
        with self.assertRaises(IndexError):
            at(None, 0)
        for args in (("unknown", 0, 1), ("reverse", 0, 1, 0),
                     ("transpose", 0, 1), ("reverse", -1, 1)):
            with self.assertRaises(ValueError):
                Edit(*args)


class AnalyticsTests(ExactOracleMixin, unittest.TestCase):
    def test_every_permutation_through_six_with_two_run_encodings(self):
        for n in range(7):
            for permutation_tuple in itertools.permutations(range(n)):
                permutation = list(permutation_tuple)
                self.assert_pair(PairIndex(pack(permutation), n), permutation)
                singletons = tuple(Run(x, 1, -1 if i % 2 else 1)
                                   for i, x in enumerate(permutation))
                self.assert_pair(PairIndex(singletons, n), permutation, False)

    def test_exhaustive_small_bridge_composition(self):
        for n in range(5):
            permutations = list(itertools.permutations(range(n)))
            for first in permutations:
                ab = pack(first)
                inverted = invert_runs(ab, n)
                expected_inverse = [first.index(i) for i in range(n)]
                self.assertEqual(expanded(inverted), expected_inverse)
                self.assertLessEqual(len(inverted), len(ab))
                for second in permutations:
                    bc = pack(second)
                    ac = compose_runs(ab, bc, n)
                    self.assertEqual(expanded(ac), [first[j] for j in second])
                    self.assertLessEqual(len(ac), len(ab) + len(bc) - 1 if n else 0)

    def test_composition_run_bound_for_long_compressed_inputs(self):
        rng = random.Random(7012026)
        n = 97
        for _ in range(300):
            roots = [identity(n), identity(n)]
            arrays = [list(range(n)), list(range(n))]
            for which in (0, 1):
                for _ in range(rng.randrange(1, 7)):
                    if rng.randrange(2):
                        l, r = sorted(rng.choices(range(n + 1), k=2))
                        roots[which] = reverse(roots[which], l, r)
                        arrays[which] = list_reverse(arrays[which], l, r)
                    else:
                        l, m, r = sorted(rng.choices(range(n + 1), k=3))
                        roots[which] = transpose(roots[which], l, m, r)
                        arrays[which] = list_transpose(arrays[which], l, m, r)
            ab, bc = (tuple(iter_runs(root)) for root in roots)
            ac = compose_runs(ab, bc, n)
            self.assertEqual(expanded(ac), [arrays[0][j] for j in arrays[1]])
            self.assertLessEqual(len(ac), len(ab) + len(bc) - 1)
            self.assertEqual(expanded(compose_runs(ac, invert_runs(ac, n), n)), list(range(n)))

    def test_histogram_atoms_parity_overlap_and_empty_cases(self):
        cases = ([4, 3, 2, 1, 0, 5, 6, 9, 8, 7],
                 [2, 3, 4, 0, 1, 9, 8, 7, 6, 5], [], [0],
                 [7, 6, 0, 1, 2, 3, 4, 5])
        for permutation in cases:
            self.assert_pair(PairIndex(pack(permutation), len(permutation)), permutation)

    def test_window_and_prefix_intersections_against_explicit_sets(self):
        rng = random.Random(617091)
        for n in range(15):
            permutation = list(range(n))
            rng.shuffle(permutation)
            index = PairIndex(pack(permutation), n)
            maxima = [max(j, x) for j, x in enumerate(permutation)]
            self.assertEqual(index.prefix_maxima.total, n)
            self.assertEqual([index.prefix_maxima.kth(j) for j in range(n)], sorted(maxima))
            for threshold in range(-2, n + 3):
                self.assertEqual(index.prefix_maxima.count_leq(threshold),
                                 sum(x <= threshold for x in maxima))
            for a_stop in range(n + 1):
                for b_stop in range(n + 1):
                    expected = len(set(range(a_stop)) & set(permutation[:b_stop]))
                    self.assertEqual(index.prefix_overlap(a_stop, b_stop), expected)
                self.assertEqual(index.prefix_overlap(a_stop),
                                 len(set(range(a_stop)) & set(permutation[:a_stop])))
                self.assertEqual(index.topk_replacements(a_stop),
                                 a_stop - len(set(range(a_stop)) & set(permutation[:a_stop])))
            for _ in range(100):
                a, b = sorted(rng.choices(range(n + 1), k=2))
                c, d = sorted(rng.choices(range(n + 1), k=2))
                self.assertEqual(index.window_overlap(a, b, c, d),
                                 len(set(range(a, b)) & set(permutation[c:d])))

    def test_displacement_sweep_against_literal_weighted_multisets(self):
        rng = random.Random(100240)
        for _ in range(300):
            pieces = []
            multiset = []
            for _ in range(rng.randrange(20)):
                low = rng.randrange(-12, 13)
                high = low + 2 * rng.randrange(9)
                weight = rng.randrange(1, 6)
                pieces.append((low, high, weight))
                for value in range(low, high + 1, 2):
                    multiset.extend([value] * weight)
            index = DisplacementIndex(pieces)
            self.assertEqual(index.total, len(multiset))
            for threshold in range(-15, 35):
                self.assertEqual(index.count_leq(threshold), sum(x <= threshold for x in multiset))
            self.assertEqual([index.kth(j) for j in range(len(multiset))], sorted(multiset))

    def test_rejects_invalid_bridges(self):
        cases = (((), 1), ((Run(0, 2), Run(1, 1)), 3),
                 ((Run(1, 3),), 3), ((Run(-1, 3),), 3),
                 ((Run(0, 3),), 2), ((), -1))
        for runs, n in cases:
            with self.assertRaises(ValueError):
                validate_runs(runs, n)
            with self.assertRaises(ValueError):
                PairIndex(runs, n)
        for n in (0, 1, 7):
            index = PairIndex(tuple(iter_runs(identity(n))), n)
            for coordinate in (-1, n):
                with self.assertRaises(IndexError):
                    index.map_b_to_a(coordinate)
                with self.assertRaises(IndexError):
                    index.map_a_to_b(coordinate)


class HistoryTests(ExactOracleMixin, unittest.TestCase):
    def test_random_fork_histories_against_record_ids(self):
        rng = random.Random(31032026)
        n = 17
        history = History(n)
        versions = [(history.root, list(range(n)))]
        for _ in range(420):
            parent, old_values = rng.choice(versions)
            if rng.randrange(2):
                l, r = sorted(rng.choices(range(n + 1), k=2))
                child = history.reverse(parent, l, r)
                values = list_reverse(old_values, l, r)
            else:
                l, m, r = sorted(rng.choices(range(n + 1), k=3))
                child = history.transpose(parent, l, m, r)
                values = list_transpose(old_values, l, m, r)
            versions.append((child, values))
            self.assert_rope(parent.root, old_values)
            self.assert_rope(child.root, values)
        for _ in range(900):
            a, av = rng.choice(versions)
            b, bv = rng.choice(versions)
            ranks = {value: i for i, value in enumerate(av)}
            permutation = [ranks[value] for value in bv]
            bridge = compile_bridge(a, b)
            self.assertEqual(bridge.n, n)
            self.assertEqual(bridge.history_edges, history_distance(a, b))
            self.assertEqual(expanded(bridge.runs), permutation)
            self.assertLessEqual(len(bridge.runs), min(n, 1 + 3 * bridge.history_edges))
            self.assert_pair(PairIndex(bridge.runs, n), permutation, False)

    def test_deep_history_cancellation_does_not_claim_small_k(self):
        history = History(12)
        initial = history.root
        current = initial
        for _ in range(1200):
            current = history.reverse(current, 0, 12)
        bridge = compile_bridge(initial, current)
        self.assertEqual(bridge.history_edges, 1200)
        self.assertEqual(expanded(bridge.runs), list(range(12)))
        self.assertEqual(PairIndex(bridge.runs, 12).kendall, 0)
        self.assertEqual(compile_bridge(current, current).history_edges, 0)

    def test_empty_singleton_noop_and_cross_history_contract(self):
        for n in (0, 1, 5):
            history = History(n)
            v = history.root
            self.assertIs(history.reverse(v, 0, 0), v)
            self.assertIs(history.transpose(v, 0, 0, n), v)
            self.assertIs(history.transpose(v, 0, n, n), v)
            self.assert_pair(PairIndex(compile_bridge(v, v).runs, n), list(range(n)))
            other = History(n)
            with self.assertRaises(ValueError):
                compile_bridge(v, other.root)
            with self.assertRaises(ValueError):
                history.reverse(other.root, 0, n)
            with self.assertRaises(ValueError):
                history.transpose(other.root, 0, 0, n)

    def test_bounded_history_comparison_and_materialized_fallback(self):
        for n in (0, 1, 2, 7, 19):
            h = History(n)
            result = compare_versions(h.root, h.root)
            self.assertEqual(result.method, "shared-root")
            self.assertEqual(result.history_edges_scanned, 0)
            self.assert_pair(result.index, list(range(n)))
            if n >= 2:
                a = h.root
                for _ in range(2 * n + 2):
                    a = h.reverse(a, 0, n)
                result = compare_versions(h.root, a)
                self.assertEqual(result.method, "materialized")
                self.assertEqual(result.history_edges_scanned, n)
                self.assertIsNone(result.history_edges)
                self.assert_pair(result.index, list(range(n)))
                b = h.reverse(h.root, 0, n)
                result = compare_versions(a, b)
                self.assertEqual(result.method, "materialized")
                self.assertEqual(result.history_edges_scanned, n)
                self.assert_pair(result.index, list(reversed(range(n))))
                near = compare_versions(h.root, b)
                self.assertEqual(near.method, "history")
                self.assertEqual(near.history_edges, 1)
                self.assert_pair(near.index, list(reversed(range(n))))
            with self.assertRaises(ValueError):
                compare_versions(h.root, History(n).root)


class HugeUniverseTests(unittest.TestCase):
    def test_full_reversal_exact_closed_forms(self):
        for n in (1, 2, 10**18 - 1, 10**18):
            history = History(n)
            rev = history.reverse(history.root, 0, n)
            bridge = compile_bridge(history.root, rev)
            index = PairIndex(bridge.runs, n)
            self.assertEqual(index.kendall, n * (n - 1) // 2)
            self.assertEqual(index.lcs_length, 1)
            self.assertEqual(index.footrule, n * n // 2)
            self.assertEqual(index.squared_displacement, n * (n * n - 1) // 3)
            self.assertEqual(index.hamming, n - n % 2)
            self.assertEqual(index.max_abs_displacement, n - 1)
            self.assertLessEqual(len(bridge.runs), 1)
            for j in sorted({0, n // 3, n // 2, n - 1}):
                self.assertEqual(index.map_b_to_a(j), n - 1 - j)
                self.assertEqual(index.signed_displacements.kth(j), -(n - 1) + 2 * j)
                expected_abs = (2 * ((j + 1) // 2) if n % 2 else 2 * (j // 2) + 1)
                self.assertEqual(index.absolute_displacements.kth(j), expected_abs)
            for stop in sorted({0, 1, n // 2, n - 1, n}):
                self.assertEqual(index.prefix_overlap(stop), max(0, 2 * stop - n))
                self.assertEqual(index.topk_replacements(stop), min(stop, n - stop))
            for threshold in (-(n + 2), -n, -1, 0, 1, n // 2, n - 1, n + 2):
                expected = max(0, min(n, (threshold + n - 1) // 2 + 1))
                self.assertEqual(index.signed_displacements.count_leq(threshold), expected)

    def test_large_rotation_exact_closed_forms(self):
        n = 10**18
        m = n // 3
        history = History(n)
        rotated = history.transpose(history.root, 0, m, n)
        bridge = compile_bridge(history.root, rotated)
        index = PairIndex(bridge.runs, n)
        self.assertEqual(index.kendall, m * (n - m))
        self.assertEqual(index.lcs_length, max(m, n - m))
        self.assertEqual(index.footrule, 2 * m * (n - m))
        self.assertEqual(index.squared_displacement, m * (n - m) * n)
        self.assertEqual(index.hamming, n)
        self.assertEqual(index.max_abs_displacement, max(m, n - m))
        self.assertEqual(index.signed_displacements.count_leq(-(n - m)), m)
        self.assertEqual(index.signed_displacements.count_leq(m - 1), m)
        self.assertEqual(index.signed_displacements.count_leq(m), n)
        self.assertEqual(index.signed_displacements.kth(m - 1), -(n - m))
        self.assertEqual(index.signed_displacements.kth(m), m)
        for stop in (0, m, n // 2, n - m, n):
            expected = max(0, stop - m) + max(0, stop - (n - m))
            self.assertEqual(index.prefix_overlap(stop), expected)
            self.assertEqual(index.topk_replacements(stop), stop - expected)
        inverse = invert_runs(bridge.runs, n)
        composed = compose_runs(bridge.runs, inverse, n)
        restored = PairIndex(composed, n)
        self.assertEqual(restored.kendall, 0)
        self.assertEqual(restored.lcs_length, n)
        self.assertEqual(restored.hamming, 0)

    def test_structural_work_does_not_grow_with_universe(self):
        observations = []
        for n in (2**10, 2**30, 2**59):
            h = History(n)
            a = h.reverse(h.root, n // 8, 7 * n // 8)
            a = h.transpose(a, n // 16, n // 4, 3 * n // 4)
            b = h.transpose(h.root, 0, n // 2, n)
            b = h.reverse(b, n // 4, n)
            reset_counters()
            bridge = compile_bridge(a, b)
            observations.append(counters())
            self.assertEqual(bridge.history_edges, 4)
            self.assertLessEqual(len(bridge.runs), 13)
            index = PairIndex(bridge.runs, n)
            self.assertEqual(index.signed_displacements.total, n)
        self.assertEqual(observations[0], observations[1])
        self.assertEqual(observations[1], observations[2])


if __name__ == "__main__":
    unittest.main()
