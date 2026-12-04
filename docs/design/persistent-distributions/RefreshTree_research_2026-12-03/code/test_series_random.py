"""Independent law checks and bit-exact edge cases for series_random."""

from collections import Counter
from fractions import Fraction
import math
import random
import unittest

from series_random import (
    SeriesStats, bernoulli_power_one_minus, bernoulli_success_positions,
    bounded_geometric,
)


class NeedChoice(Exception):
    def __init__(self, width):
        self.width = width


class ScriptedBits:
    """Expose the actual implementation's finite random decision tree."""
    def __init__(self, script):
        self.script = iter(script)

    def getrandbits(self, width):
        try:
            value = next(self.script)
        except StopIteration:
            raise NeedChoice(width) from None
        assert 0 <= value < 1 << width
        return value


def bounded_law_enumeration(operation, max_depth=12):
    """Exact probabilities of completed paths; leaves bound all missing mass.

    This enumerates the executed program's unbiased-bit branches, rather than
    reconstructing the formulas used by the sampler.
    """
    pending = [((), Fraction(1))]
    result = Counter()
    unresolved = Fraction(0)
    while pending:
        script, mass = pending.pop()
        try:
            output = operation(ScriptedBits(script))
        except NeedChoice as choice:
            if len(script) >= max_depth or choice.width > 8:
                unresolved += mass
                continue
            branches = 1 << choice.width
            pending.extend((script + (x,), mass / branches)
                           for x in range(branches))
        else:
            result[output] += mass
    assert sum(result.values(), unresolved) == 1
    return result, unresolved


class SeriesRandomTests(unittest.TestCase):
    def test_edges_and_validation(self):
        rng = random.Random(7)
        for count in [0, 1, 2, 10**30]:
            self.assertEqual(bounded_geometric(Fraction(0), count, rng), count + 1)
            self.assertEqual(bounded_geometric(Fraction(1), count, rng),
                             1 if count else count + 1)
        self.assertTrue(bernoulli_power_one_minus(Fraction(0), 100, rng))
        self.assertTrue(bernoulli_power_one_minus(Fraction(1), 0, rng))
        self.assertFalse(bernoulli_power_one_minus(Fraction(1), 1, rng))
        for probability, count in [(Fraction(-1, 3), 2), (Fraction(4, 3), 2),
                                   (Fraction(1, 3), -1)]:
            with self.assertRaises(ValueError):
                bounded_geometric(probability, count, rng)
        with self.assertRaises(ValueError):
            bernoulli_power_one_minus(Fraction(2, 3), 2, rng)

    def test_exact_power_coin_decision_trees(self):
        # A finite exploration bounds the unvisited rejection tail exactly.
        # Choose each depth to keep that tail below 1%, without expanding
        # exponentially many repeated integer-rejection branches.
        for probability, exponent, depth in [(Fraction(1, 3), 2, 6),
                                             (Fraction(1, 4), 3, 4),
                                             (Fraction(2, 7), 2, 5)]:
            result, tail = bounded_law_enumeration(
                lambda rng: bernoulli_power_one_minus(probability, exponent, rng),
                max_depth=depth)
            expected = (1 - probability) ** exponent
            self.assertLessEqual(result[True], expected)
            self.assertLessEqual(expected, result[True] + tail)
            self.assertLess(tail, Fraction(1, 100))

    def test_exact_geometric_decision_trees(self):
        for probability, count in [(Fraction(1, 2), 2), (Fraction(1, 3), 2)]:
            result, tail = bounded_law_enumeration(
                lambda rng: bounded_geometric(probability, count, rng),
                max_depth=9)
            for output in range(1, count + 2):
                expected = ((1-probability) ** count if output == count+1
                            else probability * (1-probability) ** (output-1))
                self.assertLessEqual(result[output], expected)
                self.assertLessEqual(expected, result[output] + tail)
            self.assertLess(tail, Fraction(1, 100))

    def test_geometric_histograms(self):
        rng = random.Random(74109)
        repetitions = 18000
        for probability, count in [(Fraction(1, 3), 8), (Fraction(1, 17), 9),
                                   (Fraction(7, 8), 5), (Fraction(1, 8), 16)]:
            counts = Counter(bounded_geometric(probability, count, rng)
                             for _ in range(repetitions))
            for output in range(1, count + 2):
                p = float((1-probability) ** count if output == count+1
                          else probability * (1-probability) ** (output-1))
                tolerance = 7 * math.sqrt(repetitions*p*(1-p)) + 9
                self.assertLess(abs(counts[output] - repetitions*p), tolerance)

    def test_independent_subset_law(self):
        # Check the whole 2**4 distribution, not only each coordinate marginal.
        rng = random.Random(84027)
        repetitions = 22000
        probability, count = Fraction(1, 3), 4
        counts = Counter(tuple(bernoulli_success_positions(probability, count, rng))
                         for _ in range(repetitions))
        for mask in range(1 << count):
            subset = tuple(i for i in range(count) if mask & (1 << i))
            size = len(subset)
            p = float(probability**size * (1-probability)**(count-size))
            tolerance = 7 * math.sqrt(repetitions*p*(1-p)) + 9
            self.assertLess(abs(counts[subset] - repetitions*p), tolerance)

    def test_sparse_huge_interval_has_bounded_expected_work(self):
        # No support-sized power/array is built: this exponent has 61 digits.
        rng = random.Random(20261203)
        repetitions = 1200
        count = 10**60
        stats = SeriesStats()
        for _ in range(repetitions):
            x = bounded_geometric(Fraction(1, count), count, rng, stats)
            self.assertTrue(1 <= x <= count + 1)
        self.assertEqual(stats.geometric_calls, repetitions)
        self.assertLess(stats.block_tests, 5 * repetitions)
        self.assertLess(stats.rejection_proposals, 6 * repetitions)
        self.assertLess(stats.series_terms, 30 * repetitions)
        self.assertLess(stats.max_series_terms, 64)
        self.assertLess(stats.max_operand_bits, 15000)

    def test_ducktyped_stats(self):
        class ExistingStats:
            geometric_calls = 0
            random_bits = 0
        stats = ExistingStats()
        bounded_geometric(Fraction(1, 5), 30, random.Random(97), stats)
        self.assertEqual(stats.geometric_calls, 1)
        self.assertGreater(stats.power_coin_calls, 0)
        self.assertGreater(stats.random_bits, 0)
        mapping = {}
        bounded_geometric(Fraction(1, 5), 30, random.Random(97), mapping)
        self.assertEqual(mapping['geometric_calls'], 1)


if __name__ == '__main__':
    unittest.main()
