"""Reproducible independent validation for the CDFMerge research prototype.

Run from the artifact root with ``python3 tests/test_cdfmerge.py``.  The
standalone runner writes results/test_run.log and results/test_summary.json.
Ordinary unittest discovery is also supported.  This suite tests exact
observable results against dense oracles, historical preservation, the
Wasserstein optimization problem, and counters relevant to the claimed
representation-sensitive bounds.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import asdict
from fractions import Fraction
import json
from pathlib import Path
import platform
import random
import sys
import time
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "tests"))

from cdfmerge import Arena, Stats, Version, cdf_merge, cdf_merge_with_objective, validate
import dense_oracles as oracle


F = Fraction
SEED = 20261203
COUNTS: Counter[str] = Counter()
COUNT_TABLE: list[dict[str, object]] = []


def strict_coordinates(gaps: tuple[oracle.Exact, ...]) -> tuple[Fraction, ...]:
    """Preserve positive fixture gaps, replacing internal zeros for Arena."""
    values = [F(-7)]
    for i, gap in enumerate(gaps[:-1]):
        increment = F(gap) if gap > 0 else F(i + 1, 13)
        values.append(values[-1] + increment)
    return tuple(values)


def selected_index(values: tuple[Fraction, ...], target: Fraction) -> int:
    running = F(0)
    for index, value in enumerate(values):
        running += value
        if running > target:
            return index
    raise AssertionError("A valid target must be reached")


class CDFMergeTests(unittest.TestCase):
    def audit_structure(self, version: Version, expected: tuple[Fraction, ...]) -> None:
        """Reconstruct effective masses/moments independently of query methods."""
        coords = version.arena.coordinates
        padded = expected + (F(0),) * (version.arena.size - len(expected))

        def rec(handle, inherited: Fraction) -> tuple[Fraction, Fraction]:
            node = handle.core
            effective = inherited * handle.scale
            self.assertGreaterEqual(effective, 0)
            self.assertLess(node.lo, node.hi)
            if node.hi == node.lo + 1:
                self.assertIsNone(node.left)
                self.assertIsNone(node.right)
                weight = effective * node.mass
                position = coords[min(node.lo, len(coords) - 1)]
                self.assertEqual(weight, padded[node.lo])
                self.assertEqual(effective * node.first_moment, weight * position)
                return weight, weight * position
            self.assertIsNotNone(node.left)
            self.assertIsNotNone(node.right)
            midpoint = (node.lo + node.hi) // 2
            self.assertEqual((node.left.core.lo, node.left.core.hi), (node.lo, midpoint))
            self.assertEqual((node.right.core.lo, node.right.core.hi), (midpoint, node.hi))
            left_mass, left_moment = rec(node.left, effective)
            right_mass, right_moment = rec(node.right, effective)
            mass, moment = left_mass + right_mass, left_moment + right_moment
            self.assertEqual(effective * node.mass, mass)
            self.assertEqual(effective * node.first_moment, moment)
            return mass, moment

        mass, moment = rec(version.root, F(1))
        self.assertEqual(mass, sum(expected, F(0)))
        self.assertEqual(moment, sum((a * b for a, b in zip(expected, coords)), F(0)))
        # Also execute the implementation's documented audit, separately.
        report = validate(version)
        self.assertEqual(report["leaves"], version.arena.size)
        COUNTS["independent_structural_audits"] += 1

    def assert_version(self, version: Version, values) -> None:
        expected = tuple(F(x) for x in values)
        n, total = len(expected), sum(expected, F(0))
        self.assertEqual(tuple(version.materialize()), expected)
        self.assertEqual(version.total, total)
        self.audit_structure(version, expected)
        for index in sorted({0, n // 2, n - 1}):
            self.assertEqual(version.get(index), expected[index])
        for lo, hi in ((0, n), (0, 0), (n, n), (n // 3, (2 * n) // 3)):
            self.assertEqual(version.range_mass(lo, hi), sum(expected[lo:hi], F(0)))
        if total:
            normalized = tuple(value / total for value in expected)
            self.assertEqual(tuple(version.materialize(normalize=True)), normalized)
            self.assertEqual(version.cdf(-1), 0)
            for index in sorted({0, n // 2, n - 1}):
                self.assertEqual(version.cdf(index), sum(normalized[:index + 1], F(0)))
            self.assertEqual(version.mean(), sum((p * x for p, x in zip(normalized, version.arena.coordinates)), F(0)))
            targets = {F(0), total / 2, total * F(10**6, 10**6 + 1)}
            boundary = sum(expected[:n // 2], F(0))
            if boundary < total:
                targets.add(boundary)
            for target in targets:
                self.assertEqual(version.select_mass(target), selected_index(expected, target))
                COUNTS["mass_selection_checks"] += 1
        else:
            for operation in (version.normalized, version.mean,
                              lambda: version.cdf(-1), lambda: version.select_mass(0),
                              lambda: version.materialize(normalize=True)):
                with self.assertRaises(ValueError):
                    operation()
        COUNTS["version_checks"] += 1

    def assert_objective(self, versions, raw_inputs, coordinates, *, importance=None, quantile=F(1, 2)):
        stats = Stats()
        result = cdf_merge_with_objective(versions, input_weights=importance, quantile=quantile, stats=stats)
        expected_output = oracle.cdf_merge(raw_inputs, input_weights=importance, quantile=quantile)
        self.assert_version(result.version, expected_output)
        weights = tuple(F(x) for x in importance) if importance is not None else (F(1),) * len(versions)
        gaps = oracle.gaps_from_coordinates(coordinates)
        expected = oracle.quantile_objective(expected_output, raw_inputs, gaps, weights, quantile) / sum(weights)
        self.assertEqual(result.pinball_objective, expected)
        if quantile == F(1, 2):
            w1_expected = oracle.merge_objective(expected_output, raw_inputs, gaps, weights) / sum(weights)
            self.assertEqual(result.wasserstein_objective, w1_expected)
        else:
            with self.assertRaises(ValueError):
                _ = result.wasserstein_objective
        COUNTS["objective_checks"] += 1
        return result, stats

    def test_01_all_exact_fixtures(self):
        """Seventeen independent expectations, including selector-switch masses."""
        for case in oracle.adversarial_cases():
            with self.subTest(case=case.name):
                coordinates = strict_coordinates(case.gaps)
                arena = Arena(coordinates)
                versions = tuple(arena.build(values) for values in case.inputs)
                snapshots = tuple(tuple(v.materialize()) for v in versions)
                stats = Stats()
                merged = cdf_merge(versions, input_weights=case.input_weights,
                                   rank_weights=case.rank_weights, quantile=case.quantile, stats=stats)
                self.assert_version(merged, case.expected)
                self.assertEqual(merged.total, 1)
                self.assertEqual(tuple(tuple(v.materialize()) for v in versions), snapshots)
                if case.rank_weights is None:
                    _, objective_stats = self.assert_objective(
                        versions, case.inputs, coordinates,
                        importance=case.input_weights, quantile=case.quantile)
                    self.assertEqual(stats.merge_visits, objective_stats.merge_visits)
                    self.assertEqual(stats.allocated_cores, objective_stats.allocated_cores)
                COUNTS["fixture_cases"] += 1

    def test_02_endpoint_median_can_hide_interior_switches(self):
        """Same median input at both endpoints is insufficient to reuse a block."""
        coordinates = tuple(F(i * i - 30) for i in range(9))
        arena = Arena(coordinates)
        source = arena.build((1, 0, 0, 0, F(27, 100), F(4, 100), F(19, 100), F(1, 2), 1))
        intercepts = (F(1, 5), F(1, 10), F(3, 10))
        slopes = (F(2, 5), F(4, 5), F(1, 10))
        versions = tuple(source.set(0, intercept).scale(4, 8, slope).set(8, 1 - intercept - slope)
                         for intercept, slope in zip(intercepts, slopes))
        self.assertTrue(all(v.total == 1 for v in versions))

        def core_at(version, lo, hi):
            node = version.root.core
            while (node.lo, node.hi) != (lo, hi):
                self.assertIsNotNone(node.left)
                self.assertIsNotNone(node.right)
                node = node.left.core if hi <= node.left.core.hi else node.right.core
            return node

        shared = tuple(core_at(v, 4, 8) for v in versions)
        self.assertIs(shared[0], shared[1])
        self.assertIs(shared[1], shared[2])
        before = tuple(v.cdf(3) for v in versions)
        after = tuple(v.cdf(7) for v in versions)
        self.assertEqual(sorted(range(3), key=lambda j: before[j])[1], 0)
        self.assertEqual(sorted(range(3), key=lambda j: after[j])[1], 0)
        self.assertEqual(sorted(range(3), key=lambda j: versions[j].cdf(4))[1], 1)
        self.assertEqual(sorted(range(3), key=lambda j: versions[j].cdf(5))[1], 2)
        raw = tuple(tuple(v.materialize()) for v in versions)
        expected = (F(1, 5), 0, 0, 0, F(29, 250), F(3, 200), F(69, 1000), F(1, 5), F(2, 5))
        stats = Stats()
        merged = cdf_merge(versions, stats=stats)
        self.assert_version(merged, expected)
        self.assertEqual(tuple(expected), oracle.cdf_merge(raw))
        self.assertNotEqual(tuple(merged.materialize())[4:8], tuple(versions[0].materialize())[4:8])
        self.assertGreater(stats.order_splits, 0)
        self.assert_objective(versions, raw, coordinates)
        self.assert_version(cdf_merge(versions, rank_weights=(1, 2, 3)),
                            oracle.cdf_merge(raw, rank_weights=(1, 2, 3)))
        COUNTS["interior_selector_adversaries"] += 1

    def test_03_zero_scaling_does_not_resurrect_mass(self):
        arena = Arena((-5, -1, 2, 9, 20))
        base = arena.build((2, 3, 0, 5, 7))
        zero = base.scale(0, 5, 0)
        revived = zero.set(2, 11)
        self.assert_version(zero, (0, 0, 0, 0, 0))
        self.assert_version(zero.scale(0, 5, 10**20), (0, 0, 0, 0, 0))
        self.assert_version(revived, (0, 0, 11, 0, 0))
        self.assert_version(revived.scale(1, 4, F(3, 7)), (0, 0, F(33, 7), 0, 0))
        partial = base.scale(1, 4, 0).set(2, 6).scale(0, 3, 2)
        self.assert_version(partial, (4, 0, 12, 0, 7))
        self.assert_version(base, (2, 3, 0, 5, 7))
        self.assert_version(cdf_merge((revived, base)), oracle.cdf_merge(((0, 0, 11, 0, 0), (2, 3, 0, 5, 7))))

    def test_04_global_scaling_and_constant_work(self):
        for n in (1, 3, 64, 257, 1024):
            with self.subTest(n=n):
                arena = Arena(range(n))
                raw = tuple(F((i * 7) % 13 + 1, (i % 5) + 1) for i in range(n))
                base = arena.build(raw)
                factor = F(10**40 + 39, 10**33 + 7)
                stats = Stats()
                scaled = base.scale(0, n, factor, stats=stats)
                self.assertIs(scaled.root.core, base.root.core)
                self.assertEqual(stats.allocated_cores, 0)
                self.assertEqual(stats.update_visits, 0)
                self.assert_version(scaled, tuple(factor * x for x in raw))
                merge_stats = Stats()
                out = cdf_merge((base, scaled, base.normalized()), stats=merge_stats)
                self.assert_version(out, oracle.normalized_weights(raw))
                if n > 1:
                    self.assertEqual(merge_stats.merge_visits, 1)
                    self.assertEqual(merge_stats.allocated_cores, 0)
                    self.assertEqual(merge_stats.shared_stops, 1)
                self.assertIs(base.fork(), base)

    def test_05_selection_at_zero_mass_plateaus_and_padding(self):
        arena = Arena((-10, 0, 1, 2, 100, 101, 1000))
        raw = (0, 2, 0, 0, 3, 0, 0)
        version = arena.build(raw)
        self.assertEqual(version.select_mass(0), 1)
        self.assertEqual(version.select_mass(2), 4)
        self.assertEqual(version.select_mass(F(499, 100)), 4)
        self.assert_version(version, raw)
        merged = cdf_merge((version, version.scale(0, 7, F(7, 13))))
        self.assert_version(merged, (0, F(2, 5), 0, 0, F(3, 5), 0, 0))
        with self.assertRaises(ValueError):
            version.select_mass(5)
        with self.assertRaises(ValueError):
            version.select_mass(-1)

    def test_06_quantile_order_and_input_permutation_invariance(self):
        arena = Arena((0, 1, 4, 9, 16))
        raw = ((3, 0, 0, 1, 0), (0, 3, 0, 0, 1), (1, 0, 3, 0, 0), (0, 2, 1, 4, 1))
        versions = tuple(arena.build(x) for x in raw)
        weights = (F(1, 7), F(3, 11), 0, F(5, 13))
        previous = (F(0),) * arena.n
        for tau in (0, F(1, 7), F(1, 2), F(6, 7), 1):
            merged = cdf_merge(versions, input_weights=weights, quantile=tau)
            cumulatives = tuple(merged.cdf(i) for i in range(arena.n))
            self.assertTrue(all(a <= b for a, b in zip(previous, cumulatives)))
            previous = cumulatives
            reverse = cdf_merge(tuple(reversed(versions)), input_weights=tuple(reversed(weights)), quantile=tau)
            self.assertEqual(merged.materialize(), reverse.materialize())
            self.assert_objective(versions, raw, arena.coordinates, importance=weights, quantile=tau)
        for ranks in ((1, 1, 1, 1), (0, 1, 1, 0), (5, 0, 2, 7)):
            direct = cdf_merge(versions, rank_weights=ranks)
            reverse = cdf_merge(tuple(reversed(versions)), rank_weights=ranks)
            self.assertEqual(direct.materialize(), reverse.materialize())
            self.assert_version(direct, oracle.cdf_merge(raw, rank_weights=ranks))

    def test_07_exact_simplex_optimality(self):
        cases = (
            (((2, 0, 1), (1, 2, 0)), (0, 2, 5), None, 3),
            (((1, 0, 3), (0, 3, 1), (2, 1, 1)), (-7, F(-20, 3), F(1, 3)), (2, 1, 2), 4),
            (((1, 0, 0, 1), (0, 1, 1, 0), (1, 1, 0, 0)), (0, 1, 2, 5), None, 4),
        )
        for inputs, coords, weights, denominator in cases:
            arena = Arena(coords)
            versions = tuple(arena.build(v) for v in inputs)
            gaps = oracle.gaps_from_coordinates(coords)
            importance = tuple(F(x) for x in weights) if weights is not None else (F(1),) * len(inputs)
            for tau in (0, F(1, 3), F(1, 2), F(2, 3), 1):
                with self.subTest(inputs=inputs, tau=tau):
                    result = cdf_merge_with_objective(versions, input_weights=weights, quantile=tau)
                    optimum, minimizers = oracle.brute_force_optimum(inputs, gaps, denominator, weights, quantile=tau)
                    self.assertEqual(result.pinball_objective * sum(importance), optimum)
                    self.assertIn(tuple(result.version.materialize()), minimizers)
                    COUNTS["enumerated_simplex_optima"] += 1

    def test_08_random_branching_including_previous_merges(self):
        rng = random.Random(SEED)
        for n in (1, 3, 5, 9, 17, 33):
            coords = [F(-10)]
            for _ in range(n - 1):
                coords.append(coords[-1] + F(rng.randint(1, 17), rng.randint(1, 13)))
            arena = Arena(coords)
            initial = tuple(F(rng.randrange(6), rng.randint(1, 7)) for _ in range(n))
            if sum(initial) == 0:
                initial = (F(1),) + initial[1:]
            history: list[tuple[Version, tuple[Fraction, ...], str]] = [(arena.build(initial), initial, "build")]
            for step in range(120):
                parent, raw_parent, parent_kind = rng.choice(history)
                mode = rng.randrange(7)
                if mode == 0:
                    index = rng.randrange(n)
                    value = F(rng.randrange(9), rng.randint(1, 11))
                    version = parent.set(index, value)
                    values = raw_parent[:index] + (value,) + raw_parent[index + 1:]
                    kind = "set"
                elif mode in (1, 2):
                    lo = rng.randrange(n + 1)
                    hi = rng.randrange(lo, n + 1)
                    factor = F(rng.randrange(6), rng.randint(1, 9))
                    version = parent.scale(lo, hi, factor)
                    values = tuple(x * factor if lo <= i < hi else x for i, x in enumerate(raw_parent))
                    kind = "scale"
                elif mode == 3:
                    if parent.total:
                        version = parent.normalized()
                        values = oracle.normalized_weights(raw_parent)
                        kind = "normalize"
                    else:
                        version = parent.set(0, 1)
                        values = (F(1),) + raw_parent[1:]
                        kind = "set"
                else:
                    positive = [entry for entry in history if sum(entry[1]) > 0]
                    selected = [rng.choice(positive) for _ in range(rng.randint(1, 5))]
                    inputs = tuple(entry[0] for entry in selected)
                    raw_inputs = tuple(entry[1] for entry in selected)
                    if any(entry[2] == "merge" for entry in selected):
                        COUNTS["merges_with_previous_merge_inputs"] += 1
                    aggregate_weights = tuple(F(rng.randrange(6), rng.randint(1, 7)) for _ in inputs)
                    if sum(aggregate_weights) == 0:
                        aggregate_weights = (F(1),) + aggregate_weights[1:]
                    tau = rng.choice((F(0), F(1, 4), F(1, 2), F(3, 4), F(1)))
                    if mode == 4:
                        version = cdf_merge(inputs, rank_weights=aggregate_weights)
                        values = oracle.cdf_merge(raw_inputs, rank_weights=aggregate_weights)
                        COUNTS["random_owa_merges"] += 1
                    else:
                        result, _ = self.assert_objective(inputs, raw_inputs, coords, importance=aggregate_weights, quantile=tau)
                        version = result.version
                        values = oracle.cdf_merge(raw_inputs, input_weights=aggregate_weights, quantile=tau)
                        COUNTS["random_quantile_merges"] += 1
                    kind = "merge"
                if parent_kind == "merge" and kind in ("set", "scale", "normalize"):
                    COUNTS["edits_of_previous_merge_outputs"] += 1
                self.assert_version(version, values)
                history.append((version, tuple(values), kind))
                for old_version, old_values, _ in rng.sample(history, min(3, len(history))):
                    self.assertEqual(tuple(old_version.materialize()), old_values)
                    COUNTS["historical_preservation_checks"] += 1
                COUNTS["random_branch_operations"] += 1
            for old_version, old_values, _ in history:
                self.assertEqual(tuple(old_version.materialize()), old_values)
                COUNTS["historical_preservation_checks"] += 1
        self.assertGreater(COUNTS["merges_with_previous_merge_inputs"], 30)
        self.assertGreater(COUNTS["edits_of_previous_merge_outputs"], 30)

    def test_09_replayed_operations_pay_the_same_cost(self):
        arena = Arena(range(257))
        base = arena.build((1,) * 257)
        originals = (base, base.scale(17, 205, F(5, 7)), base.set(129, 50))
        snapshots = tuple(tuple(v.materialize()) for v in originals)
        observed = []
        retained = []
        for _ in range(20):
            stats = Stats()
            output = cdf_merge(originals, stats=stats)
            retained.append(output)
            observed.append(asdict(stats))
        self.assertTrue(all(counts == observed[0] for counts in observed))
        self.assertTrue(all(v.materialize() == retained[0].materialize() for v in retained))
        self.assertEqual(tuple(tuple(v.materialize()) for v in originals), snapshots)
        update_counts = []
        for _ in range(20):
            stats = Stats()
            branch = base.scale(23, 240, F(7, 11), stats=stats).set(100, F(13, 17), stats=stats)
            update_counts.append(asdict(stats))
            self.assertGreater(branch.total, 0)
        self.assertTrue(all(counts == update_counts[0] for counts in update_counts))
        COUNTS["persistent_merge_replays"] += len(retained)
        COUNTS["persistent_update_replays"] += len(update_counts)

    def test_10_operation_count_scaling_and_dense_fallback(self):
        for n in (64, 256, 1024, 4096, 16384):
            arena = Arena(range(n))
            base = arena.build((1,) * n)
            versions = (base, base.scale(0, n // 3, F(3, 2)),
                        base.scale(n // 2, 3 * n // 4, F(5, 4)))
            stats = Stats()
            output = cdf_merge(versions, stats=stats)
            self.assertEqual(tuple(output.materialize()), oracle.cdf_merge(tuple(v.materialize() for v in versions)))
            height = (n - 1).bit_length()
            # A deliberately loose theoretical-shape gate for this fixed,
            # two-range-edit family; this is not a proof of the general bound.
            self.assertLessEqual(stats.merge_visits, 128 * (height + 1))
            self.assertLessEqual(stats.allocated_cores, stats.merge_visits)
            point_stats, range_stats = Stats(), Stats()
            base.set(n // 3, 4, stats=point_stats)
            base.scale(n // 3, 5 * n // 6, 2, stats=range_stats)
            self.assertLessEqual(point_stats.update_visits, height + 1)
            self.assertLessEqual(point_stats.allocated_cores, height)
            self.assertLessEqual(range_stats.update_visits, 4 * height + 1)
            self.assertLessEqual(range_stats.allocated_cores, 2 * height)
            COUNT_TABLE.append({
                "n": n, "inputs": 3, "range_edits_from_common_source": 2,
                "merge": asdict(stats), "point_assignment": asdict(point_stats),
                "range_scale": asdict(range_stats),
            })
        arena = Arena(range(256))
        inputs = tuple(arena.build(tuple(F(((i + j) * (2 * j + 3)) % 23 + 1) for i in range(256))) for j in range(3))
        stats = Stats()
        merged = cdf_merge(inputs, stats=stats)
        self.assert_version(merged, oracle.cdf_merge(tuple(v.materialize() for v in inputs)))
        self.assertLessEqual(stats.merge_visits, 2 * arena.size - 1)
        self.assertLessEqual(stats.allocated_cores, arena.size - 1)
        COUNT_TABLE.append({"n": 256, "inputs": 3, "independently_built": True, "merge": asdict(stats)})

    def test_11_query_counts_remain_logarithmic_after_many_merges(self):
        arena = Arena(range(513))
        current = arena.build((1,) * 513).normalized()
        reference = current
        expected = tuple(current.materialize())
        reference_values = expected
        for i in range(80):
            # Preserve total mass before merging: this makes denominator bit
            # length grow at most linearly in the chain, instead of testing
            # uncontrolled arithmetic-size growth under repeated renormalize
            # and average operations.  The property at issue is tree depth.
            source, target = (37 * i) % 513, (37 * i + 109) % 513
            moved = expected[source] / 2
            edited_values = list(expected)
            edited_values[source] -= moved
            edited_values[target] += moved
            edited = current.set(source, edited_values[source]).set(target, edited_values[target])
            self.assertEqual(edited.total, 1)
            current = cdf_merge((current, edited, reference), rank_weights=(1, 3, 2))
            expected = oracle.cdf_merge((expected, edited_values, reference_values), rank_weights=(1, 3, 2))
        height = (arena.n - 1).bit_length()
        get_stats, select_stats, range_stats = Stats(), Stats(), Stats()
        current.get(337, stats=get_stats)
        current.select_mass(F(7, 13), stats=select_stats)
        current.range_mass(73, 477, stats=range_stats)
        self.assertLessEqual(get_stats.query_visits, height + 1)
        self.assertLessEqual(select_stats.query_visits, height + 1)
        self.assertLessEqual(range_stats.query_visits, 4 * height + 1)
        self.assert_version(current, expected)
        COUNTS["chained_merge_generations"] += 80

    def test_12_validation_and_cross_arena_errors(self):
        for coords in ((), (0, 0), (2, 1)):
            with self.assertRaises(ValueError):
                Arena(coords)
        for coords in ((0.0, 1), (False, 1)):
            with self.assertRaises(TypeError):
                Arena(coords)
        arena = Arena((0, 1, 4))
        base = arena.build((1, 2, 3))
        zero = arena.build((0, 0, 0))
        for values in ((1,), (1, -1, 1)):
            with self.assertRaises(ValueError):
                arena.build(values)
        with self.assertRaises(TypeError):
            arena.build((1, 0.2, 3))
        for lo, hi in ((-1, 2), (0, 4), (2, 1)):
            with self.assertRaises(IndexError):
                base.scale(lo, hi, 2)
            with self.assertRaises(IndexError):
                base.range_mass(lo, hi)
        for index in (-1, 3):
            with self.assertRaises(IndexError):
                base.get(index)
            with self.assertRaises(IndexError):
                base.set(index, 1)
        with self.assertRaises(ValueError):
            base.scale(0, 3, -1)
        with self.assertRaises(ValueError):
            base.set(0, -1)
        with self.assertRaises(ValueError):
            cdf_merge(())
        with self.assertRaises(ValueError):
            cdf_merge((base, Arena((0, 1, 4)).build((1, 2, 3))))
        with self.assertRaises(ValueError):
            cdf_merge((base, zero), input_weights=(1, 0))
        invalid_kwargs = (
            {"input_weights": (0, 0)}, {"input_weights": (1,)},
            {"rank_weights": (-1, 2)}, {"rank_weights": (0, 0)},
            {"rank_weights": (1,)}, {"input_weights": (1, 1), "rank_weights": (1, 1)},
            {"quantile": -1}, {"quantile": 2},
        )
        for kwargs in invalid_kwargs:
            with self.subTest(kwargs=kwargs), self.assertRaises(ValueError):
                cdf_merge((base, base), **kwargs)
        self.assertIs(base.scale(1, 1, 0), base)
        self.assertIs(base.scale(0, 3, 1), base)

    def test_13_oracle_zero_length_conventions(self):
        """Nonnegative lengths are exercised separately from strict Arena axes."""
        oracle.self_test()
        inputs = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        merged = oracle.cdf_merge(inputs)
        self.assertEqual(oracle.merge_objective(merged, inputs, (0, 0, 0)), 0)
        self.assertEqual(oracle.dense_w1((1, 0), (0, 1), (0, 0)), 0)


class _Tee:
    def __init__(self, *streams):
        self.streams = streams

    def write(self, message):
        for stream in self.streams:
            stream.write(message)
            stream.flush()

    def flush(self):
        for stream in self.streams:
            stream.flush()


def main() -> int:
    results_dir = ROOT / "results"
    results_dir.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(CDFMergeTests)
    with (results_dir / "test_run.log").open("w", encoding="utf-8") as log:
        result = unittest.TextTestRunner(stream=_Tee(sys.stdout, log), verbosity=2).run(suite)
    summary = {
        "suite": "independent exact CDFMerge validation",
        "command": "python3 tests/test_cdfmerge.py",
        "python": platform.python_version(),
        "seed": SEED,
        "tests_run": result.testsRun,
        "successful": result.wasSuccessful(),
        "failures": len(result.failures),
        "errors": len(result.errors),
        "elapsed_seconds": round(time.perf_counter() - start, 6),
        "coverage_counts": dict(sorted(COUNTS.items())),
        "operation_count_cases": COUNT_TABLE,
        "scope": "Exact finite tests and counted operations; no formal verification or wall-clock performance claim.",
    }
    (results_dir / "test_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: summary[key] for key in ("tests_run", "successful", "failures", "errors", "elapsed_seconds", "coverage_counts")}, indent=2))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
