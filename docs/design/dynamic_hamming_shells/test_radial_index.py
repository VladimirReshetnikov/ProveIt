"""Run with python3 -m unittest -v test_radial_index from this directory."""

import random
import unittest
from fractions import Fraction

from radial_index import RadialIndex, SplitDistanceTransform, intersection_number


def explicit_histogram(weights, center, dimension):
    result = [0] * (dimension + 1)
    for vertex, value in enumerate(weights):
        result[(vertex ^ center).bit_count()] += value
    return result


class RadialIndexTests(unittest.TestCase):
    def test_split_factorization(self):
        for d in range(7):
            for node in range(d + 1):
                transform = SplitDistanceTransform(d, node)
                for source in range(1 << d):
                    transform.add(source, 1)
                    for target in range(1 << d):
                        self.assertEqual(transform.read(target),
                                         node ** (source ^ target).bit_count())
                    transform.add(source, -1)

    def test_intersection_numbers(self):
        for d in range(7):
            for h in range(d + 1):
                a = (1 << h) - 1
                counts = [[0] * (d + 1) for _ in range(d + 1)]
                for x in range(1 << d):
                    counts[x.bit_count()][(a ^ x).bit_count()] += 1
                for r in range(d + 1):
                    for s in range(d + 1):
                        self.assertEqual(counts[r][s], intersection_number(d, h, r, s))

    def test_every_center_and_shell(self):
        for d in range(5):
            index = RadialIndex(d)
            for source in range(1 << d):
                for s in range(d + 1):
                    shell = [int(i == s) for i in range(d + 1)]
                    index.add_profile(source, shell)
                    values = [int((source ^ x).bit_count() == s) for x in range(1 << d)]
                    for target in range(1 << d):
                        self.assertEqual(index.histogram(target),
                                         explicit_histogram(values, target, d))
                    index.add_profile(source, [-x for x in shell])

    def test_mixed_signed_rational_updates(self):
        rng = random.Random(20261203)
        for d in range(6):
            index = RadialIndex(d)
            values = [0] * (1 << d)
            for step in range(18):
                center = rng.randrange(len(values))
                profile = [Fraction(rng.randrange(-6, 7), rng.randrange(1, 5))
                           for _ in range(d + 1)]
                if step % 3:
                    index.add_profile(center, profile)
                    for vertex in range(len(values)):
                        values[vertex] += profile[(vertex ^ center).bit_count()]
                else:
                    index.add_point(center, profile[0])
                    values[center] += profile[0]
                for target in range(len(values)):
                    self.assertEqual(index.histogram(target),
                                     explicit_histogram(values, target, d))
            for target, value in enumerate(values):
                self.assertEqual(index.weight(target), value)

    def test_invalid_operations_preserve_state(self):
        index = RadialIndex(2)
        index.add_point(0, -3)
        for center, profile, error in [(1, [4, 5], ValueError),
                                       (1, [4, 5, 'x'], TypeError),
                                       (-1, [1, 2, 3], ValueError)]:
            with self.assertRaises(error):
                index.add_profile(center, profile)
            self.assertEqual(index.histogram(0), [-3, 0, 0])


if __name__ == '__main__':
    unittest.main()
