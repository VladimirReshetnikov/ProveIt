"""Deterministic correctness checks for the certified exact skip sampler.

The primary checks verify enclosures against Fraction arithmetic and exercise
one point in every exact probability interval.  They are mathematical
regression checks; a frequency test is intentionally not presented as a proof.
"""

import random
import unittest
from fractions import Fraction

from exact_random import RandomStats, bounded_geometric, dyadic_power_bounds


class RationalBitStream:
    """Binary expansion of an exact rational in [0,1), for boundary tests."""

    def __init__(self, value: Fraction):
        if not 0 <= value < 1:
            raise ValueError("uniform test point must be in [0,1)")
        self.numerator = value.numerator
        self.denominator = value.denominator

    def getrandbits(self, k: int) -> int:
        result, self.numerator = divmod(self.numerator << k, self.denominator)
        return result


class ExactRandomTests(unittest.TestCase):
    def test_power_enclosures_and_width(self):
        rng = random.Random(173)
        for _ in range(1200):
            den = rng.randrange(1, 100)
            num = rng.randrange(den + 1)
            exponent = rng.randrange(81)
            precision = rng.randrange(45)
            lo, hi = dyadic_power_bounds(num, den, exponent, precision)
            scale = 1 << precision
            exact = Fraction(num, den) ** exponent
            self.assertLessEqual(Fraction(lo, scale), exact)
            self.assertLessEqual(exact, Fraction(hi, scale))
            self.assertLessEqual(0, lo)
            self.assertLessEqual(hi, scale)
            if exponent:
                self.assertLessEqual(hi - lo, 3 * exponent - 2)
            else:
                self.assertEqual((lo, hi), (scale, scale))

    def test_every_probability_interval(self):
        for den in range(2, 11):
            for num in range(1, den):
                prob = Fraction(num, den)
                survival = 1 - prob
                for remaining in range(1, 10):
                    masses = []
                    for first in range(1, remaining + 1):
                        lower = survival ** first
                        upper = survival ** (first - 1)
                        masses.append(upper - lower)
                        self.assertEqual(upper - lower, prob * survival ** (first - 1))
                        point = (lower + upper) / 2
                        got = bounded_geometric(prob, remaining, RationalBitStream(point))
                        self.assertEqual(got, first)
                    no_success = survival ** remaining
                    masses.append(no_success)
                    got = bounded_geometric(prob, remaining, RationalBitStream(no_success / 2))
                    self.assertEqual(got, remaining + 1)
                    self.assertEqual(sum(masses), 1)

    def test_small_exact_inverse_oracle(self):
        for den in range(2, 9):
            for num in range(1, den):
                prob = Fraction(num, den)
                survival = 1 - prob
                for remaining in (1, 2, 7, 19):
                    for numerator in range(1, 1009, 47):
                        point = Fraction(numerator, 1009)
                        failures = max(
                            k for k in range(remaining + 1) if point < survival ** k
                        )
                        expected = min(remaining + 1, failures + 1)
                        self.assertEqual(
                            bounded_geometric(prob, remaining, RationalBitStream(point)),
                            expected,
                        )

    def test_exact_dyadic_boundaries(self):
        # These boundaries can be recognized exactly.  The non-dyadic
        # measure-zero boundary issue is described in the API documentation.
        for k in range(1, 10):
            point = Fraction(1, 1 << k)
            got = bounded_geometric(Fraction(1, 2), 20, RationalBitStream(point))
            self.assertEqual(got, k)

    def test_endpoint_probabilities_and_empty_interval(self):
        stats = RandomStats()
        rng = random.Random(1)
        self.assertEqual(bounded_geometric(Fraction(0), 100, rng, stats), 101)
        self.assertEqual(bounded_geometric(Fraction(1), 100, rng, stats), 1)
        self.assertEqual(bounded_geometric(Fraction(1, 3), 0, rng, stats), 1)
        self.assertEqual(stats.random_bits, 0)
        self.assertEqual(stats.geometric_calls, 3)

    def test_very_large_cap_and_tiny_probabilities(self):
        cap = 10**18
        stats = RandomStats()
        rng = random.Random(8103)
        for prob in (Fraction(1, cap), Fraction(3, 7), Fraction(1, 1 << 10000)):
            value = bounded_geometric(prob, cap, rng, stats)
            self.assertTrue(1 <= value <= cap + 1)
        # The operands never have cap-sized exponents or cap-sized
        # numerators: working precision stays logarithmic in this stress run.
        self.assertLess(stats.max_working_precision, 256)
        self.assertLess(stats.power_multiplications, 30000)
        self.assertEqual(
            bounded_geometric(Fraction(1, 1 << 10000), cap, RationalBitStream(Fraction(1, 2))),
            cap + 1,
        )
        self.assertEqual(
            bounded_geometric(1 - Fraction(1, 1 << 10000), cap, RationalBitStream(Fraction(1, 2))),
            1,
        )

    def test_precision_refinement_reuses_uniform(self):
        # This point is exceptionally close, but not equal, to a threshold.
        # A fresh uniform on refinement would destroy this deterministic law.
        prob = Fraction(2, 7)
        threshold = (1 - prob) ** 7
        for offset in (-Fraction(1, 1 << 150), Fraction(1, 1 << 150)):
            stats = RandomStats()
            point = threshold + offset
            got = bounded_geometric(prob, 30, RationalBitStream(point), stats)
            self.assertEqual(got, 8 if offset < 0 else 7)
            self.assertGreater(stats.precision_rounds, 10)
            self.assertGreater(stats.random_bits, 100)

    def test_validation(self):
        rng = random.Random(0)
        for p in (Fraction(-1, 2), Fraction(3, 2)):
            with self.assertRaises(ValueError):
                bounded_geometric(p, 10, rng)
        for cap in (-1, 2.0, True):
            with self.assertRaises(ValueError):
                bounded_geometric(Fraction(1, 2), cap, rng)
        with self.assertRaises(TypeError):
            bounded_geometric(0.5, 10, rng)


if __name__ == "__main__":
    unittest.main(verbosity=2)
