"""Exhaustive small cubes, signed rational data, interrupted rebuilds."""
import random
import unittest
from fractions import Fraction

from epoch_index import EpochRadialIndex, krawtchouk_table, walsh_steps
from radial_index import SplitDistanceTransform
from tensor_transform import TensorDistanceTransform


class EpochTests(unittest.TestCase):
    def test_shell_eigenvalues(self):
        for d in range(7):
            table = krawtchouk_table(d)
            for r in range(d + 1):
                shell = [int(x.bit_count() == r) for x in range(1 << d)]
                list(walsh_steps(shell))
                self.assertEqual(shell, [table[r][x.bit_count()] for x in range(1 << d)])

    def test_boundaries_and_partial_builds(self):
        rng = random.Random(26971)
        for d in range(5):
            for epoch_length in (1, 2, 3, 7):
                index = EpochRadialIndex(d, epoch_length, backend=SplitDistanceTransform)
                weights = [0] * (1 << d)
                for step in range(5 * epoch_length + 1):
                    center = rng.randrange(len(weights))
                    profile = [Fraction(rng.randrange(-5, 6), rng.randrange(1, 4))
                               for _ in range(d + 1)]
                    index.add_profile(center, profile)
                    for x in range(len(weights)):
                        weights[x] += profile[(x ^ center).bit_count()]
                    self.assertEqual(index.cached_epochs,
                                     max(0, (step + 1) // epoch_length - 1))
                    for target in range(len(weights)):
                        expected = [0] * (d + 1)
                        for x, value in enumerate(weights):
                            expected[(x ^ target).bit_count()] += value
                        self.assertEqual(index.histogram(target), expected)

    def test_tensor_suffix_across_cache_swaps(self):
        index = EpochRadialIndex(6, 2, backend=TensorDistanceTransform)
        weights = [0] * 64
        for step in range(9):
            source = (17 * step) % 64
            profile = [Fraction((r + step) % 5 - 2, r + 1) for r in range(7)]
            index.add_profile(source, profile)
            for x in range(64):
                weights[x] += profile[(x ^ source).bit_count()]
            for target in (0, 11, 63, source):
                expected = [0] * 7
                for x, value in enumerate(weights):
                    expected[(x ^ target).bit_count()] += value
                self.assertEqual(index.histogram(target), expected)
        self.assertEqual(index.cached_epochs, 3)

    def test_default_tensor_epoch(self):
        index = EpochRadialIndex(4)
        self.assertIsInstance(index.active.channels[0][0], TensorDistanceTransform)
        self.assertEqual(index.epoch_length, 8)
        for _ in range(2 * index.epoch_length):
            index.add_point(15, -2)
        self.assertEqual(index.cached_epochs, 1)
        self.assertEqual(index.histogram(0), [0, 0, 0, 0, -32])

    def test_failed_update_during_rebuild(self):
        index = EpochRadialIndex(3, 2)
        index.add_point(5, 3)
        index.add_point(5, -2)
        index.add_profile(1, (4, 0, 0, -3))
        before = [index.histogram(x) for x in range(8)]
        for x, profile, error in [(8, (8, 0, 0, 0), ValueError),
                                  (0, (2, -1), ValueError),
                                  (5, (4, 5, 'x', 0), TypeError)]:
            with self.assertRaises(error):
                index.add_profile(x, profile)
            self.assertEqual(before, [index.histogram(x) for x in range(8)])
        index.add_point(3, 2)
        self.assertEqual(index.cached_epochs, 1)
        self.assertEqual(index.weight(3), before[3][0] + 2)


if __name__ == '__main__':
    unittest.main()
