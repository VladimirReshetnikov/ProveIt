"""Exact correctness checks for RatioBridge; Python standard library only.

The sampling tests enumerate Bernoulli decision trees symbolically. They compare
the complete resulting probability mass function with an independent Fraction
oracle. No empirical frequency test is used as evidence of exactness.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from itertools import product
import random
import unittest
from unittest.mock import patch

import ratio_bridge as rb


F = Fraction
EXACT_CHECKS = defaultdict(int)


class _NeedChoice(Exception):
    def __init__(self, probability):
        super().__init__()
        self.probability = probability


class _NoRandom:
    """Fail if an implementation bypasses the patched Bernoulli primitive."""

    def __getattr__(self, name):
        raise AssertionError("Hidden random-source call: " + name)


def exact_pmf(thunk, max_executions=100_000):
    """Enumerate every positive-probability Bernoulli path of ``thunk(rng)``.

    Raising _NeedChoice suspends an execution at its first as-yet unspecified
    decision. Replaying a fixed prefix is safe because these are immutable data
    structures. A missing random path, invalid probability, hidden random source,
    nontermination, or a probability sum other than one fails the test.
    """
    todo = [((), F(1))]
    answer = defaultdict(F)
    executions = 0
    while todo:
        path, path_mass = todo.pop()
        cursor = 0

        def choose(probability, rng, stats=None):
            nonlocal cursor
            probability = F(probability)
            if not 0 <= probability <= 1:
                raise AssertionError("Invalid Bernoulli probability: " + str(probability))
            if probability == 0:
                return False
            if probability == 1:
                return True
            if cursor == len(path):
                raise _NeedChoice(probability)
            result = path[cursor]
            cursor += 1
            return result

        executions += 1
        if executions > max_executions:
            raise AssertionError("Symbolic sampler exceeded its finite test budget")
        with patch.object(rb, "bernoulli", choose):
            try:
                result = thunk(_NoRandom())
            except _NeedChoice as pending:
                if cursor != len(path):
                    raise AssertionError("Sampler did not consume its decision prefix")
                probability = pending.probability
                todo.append((path + (True,), path_mass * probability))
                todo.append((path + (False,), path_mass * (1 - probability)))
            else:
                if cursor != len(path):
                    raise AssertionError("Sampler consumed a noncanonical decision prefix")
                answer[result] += path_mass
    if sum(answer.values(), F(0)) != 1:
        raise AssertionError("Symbolic output mass does not sum to one")
    EXACT_CHECKS["enumerated_decision_executions"] += executions
    EXACT_CHECKS["complete_sampling_pmfs"] += 1
    return dict(answer)


def normalized(weights):
    weights = [F(x) for x in weights]
    total = sum(weights, F(0))
    if total <= 0:
        raise ValueError("A probability vector needs positive mass")
    return [x / total for x in weights]


def support_pmf(values):
    return {i: value for i, value in enumerate(values) if value}


def pair_oracle(p, q):
    common = [min(a, b) for a, b in zip(p, q)]
    delta = 1 - sum(common, F(0))
    answer = defaultdict(F)
    for i, mass in enumerate(common):
        if mass:
            answer[(i, i)] += mass
    if delta:
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                mass = max(a - q[i], F(0)) * max(b - p[j], F(0)) / delta
                if mass:
                    answer[(i, j)] += mass
    return dict(answer)


def recouple_oracle(p, q, x):
    if p[x] <= 0:
        raise ValueError("The old sample must have positive old probability")
    accept = min(F(1), q[x] / p[x])
    answer = defaultdict(F)
    if accept:
        answer[x] += accept
    residual = [max(b - a, F(0)) for a, b in zip(p, q)]
    total = sum(residual, F(0))
    if accept < 1:
        for i, mass in enumerate(residual):
            if mass:
                answer[i] += (1 - accept) * mass / total
    return dict(answer)


def mass_window_oracle(weights, lo, hi):
    """Inverse-CDF output law for a uniform RAW mass coordinate in [lo,hi)."""
    prefix = F(0)
    answer = {}
    for i, weight in enumerate(weights):
        end = prefix + weight
        intersection = max(F(0), min(end, hi) - max(prefix, lo))
        if intersection:
            answer[i] = intersection / (hi - lo)
        prefix = end
    return answer


class ExactAssertions(unittest.TestCase):
    def assert_run_certificate(self, bridge, p, q):
        n = len(p)
        previous_end = 0
        previous_run = None
        for run in bridge.runs:
            self.assertTrue(0 <= run.lo < run.hi <= n)
            self.assertGreaterEqual(run.lo, previous_end)
            for i in range(previous_end, run.lo):
                self.assertEqual((p[i], q[i]), (0, 0))
            self.assertEqual(run.p_mass, sum(p[run.lo:run.hi], F(0)))
            self.assertEqual(run.q_mass, sum(q[run.lo:run.hi], F(0)))
            self.assertEqual(run.p_prefix, sum(p[:run.lo], F(0)))
            self.assertEqual(run.q_prefix, sum(q[:run.lo], F(0)))
            self.assertGreater(run.p_mass + run.q_mass, 0)
            for i in range(run.lo, run.hi):
                self.assertEqual(p[i] * run.q_mass, q[i] * run.p_mass)
            if previous_run is not None:
                self.assertNotEqual(
                    previous_run.p_mass * run.q_mass,
                    run.p_mass * previous_run.q_mass,
                    "Adjacent proportional runs should have been coalesced",
                )
            previous_end = run.hi
            previous_run = run
        for i in range(previous_end, n):
            self.assertEqual((p[i], q[i]), (0, 0))
        self.assertEqual(sum(run.p_mass for run in bridge.runs), 1)
        self.assertEqual(sum(run.q_mass for run in bridge.runs), 1)

    def assert_scalar_oracle(self, bridge, p, q):
        self.assertEqual(bridge.overlap, sum((min(a, b) for a, b in zip(p, q)), F(0)))
        self.assertEqual(bridge.tv, sum((abs(a - b) for a, b in zip(p, q)), F(0)) / 2)
        self.assertEqual(
            bridge.triangular,
            sum(((a - b) ** 2 / (a + b) for a, b in zip(p, q) if a + b), F(0)),
        )
        spectrum = bridge.spectrum()
        for threshold in (F(0), F(1, 11), F(1, 2), F(1), F(3, 2), F(7), F(100)):
            self.assertEqual(
                spectrum.hockey_stick(threshold),
                sum((max(a - threshold * b, F(0)) for a, b in zip(p, q)), F(0)),
            )
            self.assertEqual(
                spectrum.overlap(threshold),
                sum((min(a, threshold * b) for a, b in zip(p, q)), F(0)),
            )
        for prior in (F(0), F(1, 17), F(1, 3), F(1, 2), F(4, 5), F(1)):
            self.assertEqual(
                spectrum.bayes_risk(prior),
                sum((min(prior * a, (1 - prior) * b) for a, b in zip(p, q)), F(0)),
            )
        EXACT_CHECKS["atom_scan_scalar_comparisons"] += 23


class PersistenceTests(ExactAssertions):
    def test_exact_bernoulli_primitive(self):
        class UniformInteger:
            def __init__(self, rank, denominator):
                self.rank = rank
                self.denominator = denominator

            def randrange(self, denominator):
                if denominator != self.denominator:
                    raise AssertionError("Unexpected uniform-integer denominator")
                return self.rank

        self.assertFalse(rb.bernoulli(F(0), _NoRandom()))
        self.assertTrue(rb.bernoulli(F(1), _NoRandom()))
        for denominator in range(2, 14):
            for numerator in range(1, denominator):
                probability = F(numerator, denominator)
                successes = sum(
                    rb.bernoulli(probability, UniformInteger(rank, probability.denominator))
                    for rank in range(probability.denominator)
                )
                self.assertEqual(successes, probability.numerator)
                EXACT_CHECKS["bernoulli_integer_oracle_checks"] += 1

    def test_branching_versions_against_fraction_lists(self):
        rng = random.Random(843729)
        for n in (1, 3, 7, 16, 19):
            initial = [F(rng.randrange(6), rng.randrange(1, 6)) for _ in range(n)]
            root = rb.WeightTree(initial).initial
            versions = [(root, initial)]
            for step in range(100):
                old, model = rng.choice(versions)
                expected = list(model)
                if step % 3 == 0:
                    i = rng.randrange(n)
                    value = F(rng.randrange(8), rng.randrange(1, 7))
                    new = old.set(i, value)
                    expected[i] = value
                else:
                    lo = rng.randrange(n + 1)
                    hi = rng.randrange(lo, n + 1)
                    factor = F(rng.randrange(6), rng.randrange(1, 7))
                    new = old.scale(lo, hi, factor)
                    expected[lo:hi] = [factor * x for x in expected[lo:hi]]
                versions.append((new, expected))
                self.assertEqual(new.to_list(), expected)
                self.assertEqual(old.to_list(), model)
                self.assertEqual(root.to_list(), initial)
                self.assertEqual(new.total, sum(expected, F(0)))
                self.assertEqual(new.n, n)
                for i in range(n):
                    self.assertEqual(new.weight(i), expected[i])
                for _ in range(4):
                    lo = rng.randrange(n + 1)
                    hi = rng.randrange(lo, n + 1)
                    self.assertEqual(new.range_mass(lo, hi), sum(expected[lo:hi], F(0)))
                    self.assertEqual(new.prefix_mass(hi), sum(expected[:hi], F(0)))
            for version, expected in versions:
                self.assertEqual(version.to_list(), expected)
            EXACT_CHECKS["branching_updates"] += 100

    def test_zero_subtree_revival_and_full_non_dyadic_scale(self):
        initial = rb.WeightTree([1, 2, 3, 4, 5, 6, 7]).initial
        erased = initial.scale(0, 7, 0)
        left = erased.set(0, F(7, 3)).set(4, F(1, 5))
        right = erased.set(6, F(11, 2)).scale(0, 7, F(3, 7))
        self.assertEqual(erased.to_list(), [F(0)] * 7)
        self.assertEqual(left.to_list(), [F(7, 3), 0, 0, 0, F(1, 5), 0, 0])
        self.assertEqual(right.to_list(), [0, 0, 0, 0, 0, 0, F(33, 14)])
        self.assertEqual(initial.to_list(), list(map(F, range(1, 8))))
        bridge = rb.RatioBridge(left, right)
        self.assertEqual(bridge.tv, 1)
        self.assert_run_certificate(bridge, normalized(left.to_list()), normalized(right.to_list()))

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            rb.WeightTree([-1, 2])
        with self.assertRaises(TypeError):
            rb.WeightTree([1.0, 2])
        version = rb.WeightTree([1, 0, 2]).initial
        for i in (-1, 3):
            with self.assertRaises(IndexError):
                version.weight(i)
            with self.assertRaises(IndexError):
                version.set(i, 4)
        with self.assertRaises(ValueError):
            version.set(0, -1)
        with self.assertRaises(ValueError):
            version.scale(0, 2, -1)
        with self.assertRaises(TypeError):
            version.scale(0, 2, 0.5)
        for lo, hi in ((-1, 2), (0, 4), (2, 1)):
            with self.assertRaises(ValueError):
                version.scale(lo, hi, 2)
            with self.assertRaises(ValueError):
                version.range_mass(lo, hi)
        zero = version.scale(0, 3, 0)
        with self.assertRaises(ValueError):
            zero.sample(random.Random(1))
        with self.assertRaises(ValueError):
            rb.RatioBridge(version, zero)
        for lo, hi in ((0, 0), (-1, 1), (0, 4), (2, 1)):
            with self.assertRaises(ValueError):
                version.sample_mass_interval(lo, hi, random.Random(1))
        with self.assertRaises(ValueError):
            version.sample_range(1, 2, random.Random(1))


class FrontierTests(ExactAssertions):
    def test_endpoint_frontier_bound_and_run_bound(self):
        rng = random.Random(909038)
        for n in (3, 8, 17, 64):
            root = rb.WeightTree([F(1 + i % 7) for i in range(n)]).initial
            for k in range(21):
                p = root
                q = root
                endpoints = set()
                for operation in range(k):
                    version = p if operation % 2 else q
                    if operation % 3 == 0:
                        i = rng.randrange(n)
                        version = version.set(i, F(rng.randrange(8), rng.randrange(1, 5)))
                        endpoints.update((i, i + 1))
                    else:
                        lo = rng.randrange(n)
                        hi = rng.randrange(lo + 1, n + 1)
                        factor = F(rng.randrange(5), rng.randrange(1, 5))
                        version = version.scale(lo, hi, factor)
                        endpoints.update((lo, hi))
                    if operation % 2:
                        p = version
                    else:
                        q = version
                if not p.total or not q.total:
                    continue
                stats = rb.Stats()
                bridge = rb.RatioBridge(p, q, stats=stats)
                height = (n - 1).bit_length()
                capacity = 1 << height
                e = len({x for x in endpoints if 0 < x < capacity})
                visit_bound = 1 + 2 * sum(min(1 << depth, e) for depth in range(height))
                self.assertLessEqual(stats.compare_visits, visit_bound)
                self.assertLessEqual(len(bridge.runs), min(n, 2 * k + 1))
                self.assert_run_certificate(bridge, normalized(p.to_list()), normalized(q.to_list()))
                self.assert_scalar_oracle(bridge, normalized(p.to_list()), normalized(q.to_list()))
                EXACT_CHECKS["frontier_history_bounds"] += 1

    def test_root_scale_stops_immediately(self):
        root = rb.WeightTree([F(i + 1, 3) for i in range(19)]).initial
        q = root.scale(0, 19, F(17, 29))
        stats = rb.Stats()
        bridge = rb.RatioBridge(root, q, stats=stats)
        self.assertEqual(stats.compare_visits, 1)
        self.assertEqual(len(bridge.runs), 1)
        self.assertEqual(bridge.tv, 0)

    def test_unrelated_equal_trees_need_full_structural_traversal(self):
        values = [F(i + 1, i + 2) for i in range(32)]
        p = rb.WeightTree(values).initial
        q = rb.WeightTree(values).initial
        stats = rb.Stats()
        bridge = rb.RatioBridge(p, q, stats=stats)
        self.assertEqual(stats.compare_visits, 63)
        self.assertEqual(len(bridge.runs), 1)
        self.assertEqual(bridge.tv, 0)


class ScalarTests(ExactAssertions):
    def test_select_mass_and_quantile_at_boundaries(self):
        weights = list(map(F, [0, 3, 0, 1, 4, 0, 2]))
        version = rb.WeightTree(weights).initial
        prefixes = [sum(weights[:i], F(0)) for i in range(len(weights) + 1)]
        targets = set(prefixes[:-1]) | {F(i, 7) * version.total for i in range(7)}
        for target in targets:
            if target == version.total:
                continue
            expected = next(i for i in range(len(weights)) if prefixes[i + 1] > target)
            self.assertEqual(version.select_mass(target), expected)
            self.assertEqual(version.quantile(target / version.total), expected)
        for target in (-1, version.total):
            with self.assertRaises(ValueError):
                version.select_mass(target)
        for probability in (F(-1, 7), F(1)):
            with self.assertRaises(ValueError):
                version.quantile(probability)

    def test_likelihood_tail_and_scaled_overlap(self):
        pv = rb.WeightTree([0, 2, 4, 0, 1, 3]).initial
        qv = rb.WeightTree([3, 1, 2, 0, 0, 3]).initial
        p, q = normalized(pv.to_list()), normalized(qv.to_list())
        spectrum = rb.RatioBridge(pv, qv).spectrum()
        for threshold in (F(0), F(1, 3), F(3, 5), F(1), F(3), F(100)):
            selected = [i for i in range(len(p)) if p[i] > threshold * q[i]]
            self.assertEqual(
                spectrum.tail_masses(threshold),
                (sum((p[i] for i in selected), F(0)), sum((q[i] for i in selected), F(0))),
            )
        for a in (F(0), F(1, 3), F(2)):
            for b in (F(0), F(2, 5), F(7)):
                self.assertEqual(
                    spectrum.scaled_overlap(a, b),
                    sum((min(a * x, b * y) for x, y in zip(p, q)), F(0)),
                )

    def test_all_small_integer_probability_pairs(self):
        profiles = [weights for weights in product(range(3), repeat=3) if any(weights)]
        for left in profiles:
            p = normalized(left)
            pv = rb.WeightTree(left).initial
            for right in profiles:
                q = normalized(right)
                bridge = rb.RatioBridge(pv, rb.WeightTree(right).initial)
                self.assert_run_certificate(bridge, p, q)
                self.assert_scalar_oracle(bridge, p, q)
                EXACT_CHECKS["exhaustive_scalar_pairs"] += 1

    def test_spectrum_invalid_arguments(self):
        p = rb.WeightTree([1, 2, 0]).initial
        q = rb.WeightTree([0, 2, 1]).initial
        spectrum = rb.RatioBridge(p, q).spectrum()
        for prior in (F(-1, 10), F(11, 10)):
            with self.assertRaises(ValueError):
                spectrum.bayes_risk(prior)
        with self.assertRaises(ValueError):
            spectrum.hockey_stick(-1)


class ExactSamplerTests(ExactAssertions):
    def test_public_component_sampler_complete_laws(self):
        profiles = [weights for weights in product(range(2), repeat=3) if any(weights)]
        for left in profiles:
            p = normalized(left)
            pv = rb.WeightTree(left).initial
            for right in profiles:
                q = normalized(right)
                bridge = rb.RatioBridge(pv, rb.WeightTree(right).initial)
                cases = (
                    (bridge.sample_common, [min(a, b) for a, b in zip(p, q)]),
                    (bridge.sample_p_residual, [max(a - b, F(0)) for a, b in zip(p, q)]),
                    (bridge.sample_q_residual, [max(b - a, F(0)) for a, b in zip(p, q)]),
                )
                for sampler, masses in cases:
                    total = sum(masses, F(0))
                    if total:
                        actual = exact_pmf(lambda rng, sampler=sampler: sampler(rng))
                        self.assertEqual(actual, support_pmf([mass / total for mass in masses]))
                        EXACT_CHECKS["public_component_sampler_laws"] += 1
                    else:
                        with self.assertRaises(ValueError):
                            sampler(_NoRandom())
                        EXACT_CHECKS["public_component_zero_mass_errors"] += 1

    def test_mixture_coupling_complete_laws(self):
        profiles = [weights for weights in product(range(2), repeat=3) if any(weights)]
        parameters = (F(0), F(1, 3), F(2, 3), F(1))
        for left in profiles:
            p = normalized(left)
            pv = rb.WeightTree(left).initial
            for right in profiles:
                q = normalized(right)
                bridge = rb.RatioBridge(pv, rb.WeightTree(right).initial)
                for s in parameters:
                    ps = [(1 - s) * a + s * b for a, b in zip(p, q)]
                    for t in parameters:
                        pt = [(1 - t) * a + t * b for a, b in zip(p, q)]
                        self.assertEqual(bridge.mixture_tv(s, t), abs(s - t) * bridge.tv)
                        actual = exact_pmf(lambda rng, s=s, t=t: bridge.sample_mixture_pair(s, t, rng))
                        self.assertEqual(actual, pair_oracle(ps, pt), (left, right, s, t))
                        EXACT_CHECKS["mixture_coupling_laws"] += 1

    def test_interval_sampler_complete_laws(self):
        profiles = (
            [F(1)],
            [F(1), F(0), F(2)],
            [F(0), F(2, 3), F(1, 5), F(0), F(7, 4)],
            [F(1, 7), F(3, 11), F(5, 13), F(2, 3)],
        )
        for weights in profiles:
            version = rb.WeightTree(weights).initial
            self.assertEqual(exact_pmf(lambda rng: version.sample(rng)), support_pmf(normalized(weights)))
            cuts = sorted(set([F(0), version.total] + [version.total * F(i, 7) for i in range(1, 7)]))
            for lo, hi in zip(cuts, cuts[1:]):
                self.assertEqual(
                    exact_pmf(lambda rng, lo=lo, hi=hi: version.sample_mass_interval(lo, hi, rng)),
                    mass_window_oracle(weights, lo, hi),
                )
            for lo in range(len(weights)):
                for hi in range(lo + 1, len(weights) + 1):
                    total = sum(weights[lo:hi], F(0))
                    if total:
                        expected = {i: weights[i] / total for i in range(lo, hi) if weights[i]}
                        self.assertEqual(
                            exact_pmf(lambda rng, lo=lo, hi=hi: version.sample_range(lo, hi, rng)),
                            expected,
                        )

    def test_exhaustive_three_atom_maximal_couplings(self):
        profiles = [weights for weights in product(range(3), repeat=3) if any(weights)]
        for left in profiles:
            p = normalized(left)
            pv = rb.WeightTree(left).initial
            for right in profiles:
                q = normalized(right)
                bridge = rb.RatioBridge(pv, rb.WeightTree(right).initial)
                actual = exact_pmf(lambda rng: bridge.sample_pair(rng))
                self.assertEqual(actual, pair_oracle(p, q), (left, right))
                pmarginal = defaultdict(F)
                qmarginal = defaultdict(F)
                for (x, y), probability in actual.items():
                    pmarginal[x] += probability
                    qmarginal[y] += probability
                self.assertEqual(dict(pmarginal), support_pmf(p))
                self.assertEqual(dict(qmarginal), support_pmf(q))
                self.assertEqual(sum((mass for (x, y), mass in actual.items() if x == y), F(0)), bridge.overlap)
                EXACT_CHECKS["exhaustive_coupling_pairs"] += 1

    def test_exhaustive_fixed_sample_recoupling(self):
        profiles = [weights for weights in product(range(3), repeat=3) if any(weights)]
        for left in profiles:
            p = normalized(left)
            pv = rb.WeightTree(left).initial
            for right in profiles:
                q = normalized(right)
                bridge = rb.RatioBridge(pv, rb.WeightTree(right).initial)
                aggregate = defaultdict(F)
                diagonal = F(0)
                for x in range(3):
                    if p[x] == 0:
                        with self.assertRaises(ValueError):
                            bridge.recouple(x, random.Random(1))
                        continue
                    actual = exact_pmf(lambda rng, x=x: bridge.recouple(x, rng))
                    self.assertEqual(actual, recouple_oracle(p, q, x), (left, right, x))
                    certified = exact_pmf(lambda rng, x=x: bridge.recouple_certified(x, rng))
                    self.assertEqual(certified, actual)
                    for y, probability in actual.items():
                        aggregate[y] += p[x] * probability
                    diagonal += p[x] * actual.get(x, F(0))
                    EXACT_CHECKS["fixed_sample_transfer_kernels"] += 1
                self.assertEqual(dict(aggregate), support_pmf(q))
                self.assertEqual(diagonal, bridge.overlap)

    def test_threshold_residual_complete_laws(self):
        profiles = [weights for weights in product(range(2), repeat=4) if any(weights)]
        for left in profiles:
            p = normalized(left)
            pv = rb.WeightTree(left).initial
            for right in profiles:
                q = normalized(right)
                spectrum = rb.RatioBridge(pv, rb.WeightTree(right).initial).spectrum()
                for threshold in (F(0), F(1, 3), F(1), F(7, 3), F(5)):
                    residual = [max(a - threshold * b, F(0)) for a, b in zip(p, q)]
                    total = sum(residual, F(0))
                    if total:
                        actual = exact_pmf(lambda rng, threshold=threshold: spectrum.sample_positive(threshold, rng))
                        self.assertEqual(actual, support_pmf([mass / total for mass in residual]), (left, right, threshold))
                        EXACT_CHECKS["threshold_residual_laws"] += 1
                    else:
                        with self.assertRaises(ValueError):
                            spectrum.sample_positive(threshold, random.Random(1))

                    common = [min(a, threshold * b) for a, b in zip(p, q)]
                    overlap = sum(common, F(0))
                    if overlap:
                        actual = exact_pmf(lambda rng, threshold=threshold: spectrum.sample_overlap(threshold, rng))
                        self.assertEqual(actual, support_pmf([mass / overlap for mass in common]), (left, right, threshold))
                        EXACT_CHECKS["threshold_overlap_laws"] += 1
                    else:
                        with self.assertRaises(ValueError):
                            spectrum.sample_overlap(threshold, random.Random(1))

    def test_zero_revival_shared_run_sampling(self):
        root = rb.WeightTree([2, 0, 3, 4, 0, 1, 7]).initial
        p = root.scale(1, 6, F(3, 2)).set(1, F(5, 3)).scale(3, 5, 0)
        q = root.scale(0, 7, F(7, 11)).set(4, F(2, 7)).scale(2, 6, F(5, 3))
        bridge = rb.RatioBridge(p, q)
        pn, qn = normalized(p.to_list()), normalized(q.to_list())
        self.assertEqual(exact_pmf(lambda rng: bridge.sample_pair(rng)), pair_oracle(pn, qn))
        self.assert_run_certificate(bridge, pn, qn)
        self.assert_scalar_oracle(bridge, pn, qn)


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromModule(__import__(__name__))
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print("Exact verification counters:")
    for key, value in sorted(EXACT_CHECKS.items()):
        print("  {}: {}".format(key, value))
    raise SystemExit(0 if result.wasSuccessful() else 1)
