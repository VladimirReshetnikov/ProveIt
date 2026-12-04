"""Semantic checks for lazy exact exponential clocks and index integration.

Run: python -m unittest -v test_exact_sampling.py
The primary comparisons use scripted rational binary expansions and exact
integer/rational inequalities.  The small-law experiment is secondary.
"""

from fractions import Fraction
import random
import unittest

from exact_sampling import (ExactClock, LazyUniform, build_weighted,
                            sampling_experiment, scale_weights)
from turnover import RangeAffine, TurnoverIndex


class RationalBits:
    """Deterministic binary expansion of a known rational in (0,1)."""

    def __init__(self, value: Fraction):
        if not 0 < value < 1:
            raise ValueError("test value must be inside (0,1)")
        self.remainder = value.numerator
        self.denominator = value.denominator

    def __call__(self, bits: int) -> int:
        result = 0
        for _ in range(bits):
            self.remainder *= 2
            bit, self.remainder = divmod(self.remainder, self.denominator)
            result = (result << 1) | bit
        return result


def scripted(value: Fraction, factor=Fraction(1), block=8) -> ExactClock:
    return ExactClock(LazyUniform(RationalBits(value), block), factor)


class ExactSamplingTests(unittest.TestCase):
    def test_uniform_interval_contains_scripted_real(self):
        value = Fraction(3, 7)
        uniform = LazyUniform(RationalBits(value), initial_bits=3)
        old_lo, old_hi = uniform.interval()
        for expected_bits in (3, 6, 12, 24):
            uniform.refine()
            lo, hi = uniform.interval()
            self.assertEqual(uniform.bits, expected_bits)
            self.assertLessEqual(lo, value)
            self.assertLessEqual(value, hi)
            self.assertLessEqual(old_lo, lo)
            self.assertLessEqual(hi, old_hi)
            self.assertEqual(hi - lo, Fraction(1, 1 << expected_bits))
            old_lo, old_hi = lo, hi

    def test_strict_dyadic_separation(self):
        # -log(3/4) < -log(1/4), certified solely by rational intervals.
        small = scripted(Fraction(3, 4))
        large = scripted(Fraction(1, 4))
        self.assertLess(small, large)
        lo, _ = small.uniform.interval()
        _, hi = large.uniform.interval()
        self.assertGreater(lo, hi)

    def test_rational_factors_use_correct_direction(self):
        # (1/4)^(1/3) > 1/2 since 1/4 > (1/2)^3.
        first = scripted(Fraction(1, 4), Fraction(1, 3))
        second = scripted(Fraction(1, 2))
        self.assertLess(first, second)
        self.assertGreater(second, first)
        self.assertNotEqual(first, second)

    def test_many_rational_power_comparisons(self):
        values = [Fraction(1, 9), Fraction(2, 7), Fraction(3, 5),
                  Fraction(7, 8)]
        factors = [Fraction(2, 3), Fraction(5, 7), Fraction(4, 5),
                   Fraction(3, 2)]
        clocks = [scripted(u, f) for u, f in zip(values, factors)]
        for i in range(len(values)):
            for j in range(i + 1, len(values)):
                a = factors[i].numerator * factors[j].denominator
                b = factors[j].numerator * factors[i].denominator
                expected = values[i] ** a > values[j] ** b
                self.assertNotEqual(values[i] ** a, values[j] ** b)
                self.assertEqual(clocks[i] < clocks[j], expected)

    def test_nearby_values_require_more_than_machine_precision(self):
        first = scripted(Fraction(1, 2) + Fraction(1, 1 << 80))
        second = scripted(Fraction(1, 2))
        self.assertLess(first, second)
        self.assertGreaterEqual(max(first.uniform.bits,
                                    second.uniform.bits), 80)

    def test_same_uniform_equality_and_scale_without_revealing_bits(self):
        uniform = LazyUniform(lambda bits: (_ for _ in ()).throw(
            AssertionError("same-tape comparison should not reveal bits")))
        first = ExactClock(uniform, Fraction(2, 3))
        same = Fraction(3, 7) * first * Fraction(7, 3)
        larger = first * 2
        self.assertEqual(first, same)
        self.assertLess(first, larger)
        self.assertEqual(uniform.bits, 0)
        self.assertIs(first + 0, first)
        self.assertIs(Fraction(0) + first, first)
        self.assertEqual(first / 2, ExactClock(uniform, Fraction(1, 3)))

    def test_invalid_arithmetic_and_sources(self):
        clock = scripted(Fraction(1, 2))
        for bad in (0, -1):
            with self.assertRaises(ValueError):
                _ = clock * bad
        with self.assertRaises(TypeError):
            _ = clock * 0.5
        with self.assertRaises(TypeError):
            _ = clock + 1
        with self.assertRaises(ValueError):
            LazyUniform(lambda bits: -1).refine()
        with self.assertRaises(ValueError):
            LazyUniform(lambda bits: 1 << bits).refine()
        with self.assertRaises(ValueError):
            build_weighted({0: 0}, 1)
        with self.assertRaises(TypeError):
            build_weighted({0: 0.25}, 1)

    def test_exact_scores_work_in_persistent_index(self):
        # U=7/8,3/4,1/2,1/4 gives increasing scores in that order.
        scores = {0: scripted(Fraction(1, 4)),
                  1: scripted(Fraction(1, 2)),
                  2: scripted(Fraction(3, 4)),
                  3: scripted(Fraction(7, 8))}
        old = TurnoverIndex.build(scores, 2)
        self.assertEqual([key for key, _ in old.selected_items()], [2, 3])
        result = scale_weights(old, 0, 2, 100)
        new = result.version
        self.assertEqual([key for key, _ in new.selected_items()], [0, 1])
        self.assertEqual(set(result.entered), {0, 1})
        self.assertEqual(set(result.exited), {2, 3})
        self.assertEqual(result.stats.swaps, 2)
        self.assertEqual([key for key, _ in old.selected_items()], [2, 3])
        self.assertIs(old.get(0).uniform, new.get(0).uniform)
        self.assertEqual(old.get(0).factor, 1)
        self.assertEqual(new.get(0).factor, Fraction(1, 100))
        restored = scale_weights(new, 0, 2, Fraction(1, 100)).version
        self.assertEqual([key for key, _ in restored.selected_items()], [2, 3])

    def test_group_scale_monotonicity_on_reproducible_tapes(self):
        rng = random.Random(6241)
        for _ in range(40):
            old = build_weighted({i: i + 1 for i in range(8)}, 3,
                                 rng.getrandbits)
            new = scale_weights(old, 2, 6, Fraction(7, 3)).version
            before = {key for key, _ in old.selected_items()}
            after = {key for key, _ in new.selected_items()}
            group = {2, 3, 4, 5}
            self.assertLessEqual(before & group, after & group)
            self.assertLessEqual(after - group, before - group)
            self.assertEqual(len(before - after),
                             len(after & group) - len(before & group))

    def test_exact_clocks_through_dense_fallback_with_pending_tags(self):
        # Every original score lies between log(2) and log(256/65).
        # Dividing scores of the outside half by 4 makes all of them beat
        # every selected score.  This forces the dense branch after some
        # provisional swaps, and its source roots still carry lazy tags.
        n, k = 64, 32
        scores = {i: scripted(Fraction(128 - i, 256)) for i in range(n)}
        original = TurnoverIndex.build(scores, k)
        tagged = original.transform_all(Fraction(3, 2)).version
        old_items = list(tagged.selected_items())
        result = tagged.transaction(
            [RangeAffine(k, n, Fraction(1, 4), 0)], dense_fallback=True)
        self.assertEqual(result.stats.dense_rebuilds, 1)
        self.assertGreater(result.stats.swaps, 0)
        self.assertLess(result.stats.swaps, k)
        self.assertEqual(set(result.entered), set(range(k, n)))
        self.assertEqual(set(result.exited), set(range(k)))
        self.assertEqual([i for i, _ in result.version.selected_items()],
                         list(range(k, n)))
        self.assertEqual(list(tagged.selected_items()), old_items)
        self.assertEqual([i for i, _ in original.selected_items()],
                         list(range(k)))
        result.version.check_invariants()
        for i in range(n):
            current = result.version.get(i)
            self.assertIs(current.uniform, original.get(i).uniform)
            self.assertEqual(current.factor,
                             Fraction(3, 8) if i >= k else Fraction(3, 2))

    def test_small_plackett_luce_law_empirically(self):
        report = sampling_experiment(trials=6000, seed=314159)
        self.assertEqual(sum(row["observed_count"]
                             for row in report["distribution_checks"]), 6000)
        for row in report["distribution_checks"]:
            # This loose fixed-seed check is secondary to exact semantic tests.
            self.assertLess(row["absolute_error"], 0.03)


if __name__ == "__main__":
    unittest.main(verbosity=2)
