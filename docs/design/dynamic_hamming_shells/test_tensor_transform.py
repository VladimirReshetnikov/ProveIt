"""Exact tests for the six-bit seed, tensor expansion, and profile interface."""

from fractions import Fraction
from random import Random
import unittest

from radial_index import RadialIndex
from tensor_transform import GateTrie, TensorDistanceTransform


class TensorTransformTests(unittest.TestCase):
    def test_gate_trie_deletion_and_retirement(self):
        for address_count, keys in ((1, [0]), (65 ** 2, [0, 1, 64, 65, 66, 4224])):
            trie = GateTrie(address_count)
            for key in keys:
                trie[key] = key + 2
                trie[key] = key - 1
            self.assertEqual(len(trie), len(keys))
            for key in keys[::2]:
                self.assertEqual(trie.pop(key), key - 1)
                self.assertIsNone(trie.get(key))
                self.assertIsNone(trie.pop(key, None))
                trie[key] = key - 1
            self.assertEqual(dict(trie.popitem() for _ in keys),
                             {key: key - 1 for key in keys})
            self.assertFalse(trie)
            self.assertEqual(trie.root.children, [None, None])
            with self.assertRaises(KeyError):
                trie.popitem()

    def test_exhaustive_seed(self):
        for node in (0, 1, 2, -2, Fraction(2, 3)):
            transform = TensorDistanceTransform(6, node)
            for x in range(64):
                row = dict(transform.residual[x])
                self.assertLessEqual(len(row), 29)
                for y in range(64):
                    value = transform.rank_one[x] * transform.rank_one[y] + row.get(y+1, 0)
                    self.assertEqual(value, node ** (x ^ y).bit_count())

    def test_dynamic_transform_and_padded_digits(self):
        rng = Random(649)
        for dimension in (0, 1, 6, 7, 12, 13):
            size = 1 << dimension
            for node in (0, 1, 2, Fraction(-1, 3)):
                transform = TensorDistanceTransform(dimension, node)
                samples = []
                for step in range(10):
                    x = rng.randrange(size)
                    w = rng.randrange(-4, 5)
                    transform.add(x, w)
                    samples.append((x, w))
                    for y in (0, size - 1, x, rng.randrange(size)):
                        expected = sum(weight * node ** (source ^ y).bit_count()
                                       for source, weight in samples)
                        self.assertEqual(transform.read(y), expected)
                blank = transform.empty_copy()
                self.assertFalse(blank.middle)
                self.assertIs(blank.plans, transform.plans)
                for x, w in samples:
                    transform.add(x, -w)
                self.assertFalse(transform.middle)

    def test_gate_bounds(self):
        rng = Random(650)
        for dimension in (6, 12, 18, 24):
            transform = TensorDistanceTransform(dimension, 2)
            vertex = rng.randrange(1 << dimension)
            for side, bound in ((True, transform.max_update_gates),
                                (False, transform.max_query_gates)):
                terms = dict(transform._terms(vertex, side))
                self.assertEqual(len(terms), bound)
                self.assertLess(max(terms), 65 ** transform.blocks)

    def test_alternating_orientation_counts(self):
        for blocks, update, query in [
            (1, 2, 30),
            (2, 60, 60),
            (4, 2816, 2816),
            (8, 5107456, 5107456),
            (12, 8647479296, 8647479296),
        ]:
            transform = TensorDistanceTransform(6 * blocks, 2)
            self.assertEqual((transform.max_update_gates, transform.max_query_gates),
                             (update, query))

    def test_radial_backend(self):
        d = 7
        table = RadialIndex(d, backend=TensorDistanceTransform)
        table.add_profile(75, range(d + 1))
        table.add_point(11, Fraction(-5, 2))
        blank = table.empty_copy()
        self.assertIsInstance(blank.channels[0][0], TensorDistanceTransform)
        self.assertEqual(blank.histogram(75), [0] * (d + 1))
        for center in (0, 1, 11, 28, 75, 120):
            expected = [0] * (d + 1)
            for x in range(1 << d):
                value = (x ^ 75).bit_count() - (Fraction(5, 2) if x == 11 else 0)
                expected[(x ^ center).bit_count()] += value
            self.assertEqual(table.histogram(center), expected)


if __name__ == '__main__':
    unittest.main()
