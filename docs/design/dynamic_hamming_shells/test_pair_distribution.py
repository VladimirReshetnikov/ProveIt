"""Independent direct pair enumeration for the maintained distance distribution."""

import random
import unittest
from fractions import Fraction

from pair_distribution import PairDistribution


def enumerate_pairs(weights, dimension):
    result = [0] * (dimension + 1)
    for x, wx in enumerate(weights):
        for y, wy in enumerate(weights):
            result[(x ^ y).bit_count()] += wx * wy
    return tuple(result)


class PairDistributionTests(unittest.TestCase):
    def test_signed_rational_updates(self):
        rng = random.Random(8120)
        for d in range(6):
            table = PairDistribution(d)
            weights = [0] * (1 << d)
            for t in range(12):
                center = rng.randrange(1 << d)
                profile = [Fraction(rng.randrange(-4, 5), rng.randrange(1, 4))
                           for _ in range(d + 1)]
                if t % 2:
                    table.add_point(center, profile[0])
                    weights[center] += profile[0]
                else:
                    table.add_profile(center, profile)
                    for x in range(1 << d):
                        weights[x] += profile[(x ^ center).bit_count()]
                self.assertEqual(table.ordered_pairs(), enumerate_pairs(weights, d))
                self.assertEqual(table.ordered_pairs_at(0), sum(v * v for v in weights))
                self.assertEqual(sum(table.ordered_pairs()), sum(weights) ** 2)

    def test_two_points_and_cancellation(self):
        table = PairDistribution(2)
        table.add_point(0, 2)
        table.add_point(3, -3)
        self.assertEqual(table.ordered_pairs(), (13, 0, -12))
        table.add_profile(0, [-2, 0, 3])
        self.assertEqual(table.ordered_pairs(), (0, 0, 0))

    def test_invalid_profile_keeps_pair_data(self):
        table = PairDistribution(1)
        table.add_point(0, 2)
        for args in [(0, [1]), (3, [0, 1])]:
            with self.assertRaises(ValueError):
                table.add_profile(*args)
            self.assertEqual(table.ordered_pairs(), (4, 0))


if __name__ == '__main__':
    unittest.main()
