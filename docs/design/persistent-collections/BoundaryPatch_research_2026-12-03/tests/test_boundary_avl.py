"""Independent vector/set oracles for the persistent AVL boundary core."""

import itertools
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import boundary_avl as b


def plain_runs(values, lo=0, hi=None):
    if hi is None:
        hi = len(values)
    out = []
    i = lo
    while i < hi:
        if not values[i]:
            i += 1
            continue
        j = i + 1
        while j < hi and values[j]:
            j += 1
        out.append((i, j))
        i = j
    return out


class BoundaryAVLTests(unittest.TestCase):
    def check_mask(self, mask, values, check_all_ranges=False):
        b.validate_mask(mask)
        self.assertEqual(mask.n, len(values))
        self.assertEqual([b.bit(mask, i) for i in range(mask.n)], list(values))
        self.assertEqual(b.total_mass(mask), sum(values))
        self.assertEqual(b.mass(mask), sum(values))
        self.assertEqual(list(b.iter_runs(mask)), plain_runs(values))
        self.assertEqual(b.run_count(mask), len(plain_runs(values)))
        self.assertEqual(
            [b.select_run(mask, k) for k in range(b.run_count(mask))],
            plain_runs(values),
        )
        self.assertEqual(
            [b.select_one(mask, k) for k in range(sum(values))],
            [i for i, v in enumerate(values) if v],
        )
        for end in range(mask.n + 1):
            self.assertEqual(b.prefix_mass(mask, end), sum(values[:end]))
        if check_all_ranges:
            for lo in range(mask.n + 1):
                for hi in range(lo, mask.n + 1):
                    self.assertEqual(b.mass(mask, lo, hi), sum(values[lo:hi]))
                    self.assertEqual(list(b.iter_runs(mask, lo, hi)), plain_runs(values, lo, hi))

    def test_every_short_bitvector(self):
        for n in range(9):
            for values in itertools.product((False, True), repeat=n):
                mask = b.from_bits(values)
                self.check_mask(mask, values, check_all_ranges=True)
                self.check_mask(b.complement(mask), [not x for x in values])

    def test_all_small_aligned_splices(self):
        n = 5
        vectors = list(itertools.product((False, True), repeat=n))
        masks = [b.from_bits(v) for v in vectors]
        for ai, av in enumerate(vectors):
            for ci, cv in enumerate(vectors):
                for lo in range(n + 1):
                    for hi in range(lo, n + 1):
                        result = b.splice(masks[ai], masks[ci], lo, hi)
                        expected = av[:lo] + cv[lo:hi] + av[hi:]
                        b.validate_mask(result)
                        self.assertEqual(list(b.iter_runs(result)), plain_runs(expected))
                        self.assertEqual(b.total_mass(result), sum(expected))
        for mask, values in zip(masks, vectors):
            self.check_mask(mask, values)

    def test_branching_copy_histories(self):
        rng = random.Random(40903)
        n = 113
        initial = [rng.randrange(2) for _ in range(n)]
        versions = [(b.from_bits(initial), initial)]
        for step in range(2500):
            target, tv = rng.choice(versions)
            if step % 4 == 0:
                sv = [rng.randrange(2)] * n
                source = b.uniform(n, sv[0])
            elif step % 4 == 1:
                sv = [rng.randrange(2) for _ in range(n)]
                source = b.from_bits(sv)
            else:
                source, sv = rng.choice(versions)
            lo, hi = sorted((rng.randrange(n + 1), rng.randrange(n + 1)))
            new = b.splice(target, source, lo, hi)
            expected = tv[:lo] + sv[lo:hi] + tv[hi:]
            versions.append((new, expected))
            b.validate_mask(new)
            self.assertEqual(list(b.iter_runs(new)), plain_runs(expected))
            if step % 53 == 0:
                self.check_mask(new, expected)
                old, ov = rng.choice(versions)
                self.check_mask(old, ov)
        for mask, values in versions[::97]:
            self.check_mask(mask, values)

    def test_ordered_set_primitives(self):
        rng = random.Random(121)
        versions = [(None, set())]
        for step in range(2200):
            root, old = rng.choice(versions)
            key = rng.randrange(160)
            if rng.randrange(2):
                new = b.insert(root, key)
                expected = old | {key}
            else:
                new = b.delete(root, key)
                expected = old - {key}
            versions.append((new, expected))
            b.validate_tree(new)
            self.assertEqual(list(b.iter_keys(new)), sorted(expected))
            if step % 11 == 0:
                cut = rng.randrange(162) - 1
                left, present, right = b.split(new, cut)
                b.validate_tree(left)
                b.validate_tree(right)
                self.assertEqual(list(b.iter_keys(left)), sorted(x for x in expected if x < cut))
                self.assertEqual(present, cut in expected)
                self.assertEqual(list(b.iter_keys(right)), sorted(x for x in expected if x > cut))
                rebuilt = b.join(left, cut, right) if present else b.concat(left, right)
                b.validate_tree(rebuilt)
                self.assertEqual(list(b.iter_keys(rebuilt)), sorted(expected))
        for root, values in versions[::31]:
            self.assertEqual(list(b.iter_keys(root)), sorted(values))

    def test_large_dense_slice_sharing(self):
        n = 2 ** 15
        source = b.from_sorted_boundaries(n, False, list(range(1, n)))
        target = b.uniform(n)
        stats = b.Stats()
        out = b.splice(target, source, n // 4, 3 * n // 4, stats)
        b.validate_mask(out)
        self.assertEqual(b.total_mass(out), n // 4)
        self.assertLess(stats.allocations, 40 * n.bit_length())
        self.assertLess(stats.visits, 40 * n.bit_length())
        self.assertGreater(out.root.size, 10000)
        stats.clear()
        self.assertIs(b.splice(target, source, 0, n, stats), source)
        self.assertEqual((stats.visits, stats.allocations), (0, 0))

    def test_invalid_arguments_and_empty_vector(self):
        empty = b.uniform(0, True)
        self.check_mask(empty, [])
        self.assertIs(b.splice(empty, empty, 0, 0), empty)
        with self.assertRaises(IndexError):
            b.bit(empty, 0)
        with self.assertRaises(IndexError):
            b.select_one(empty, 0)
        with self.assertRaises(IndexError):
            b.select_run(empty, 0)
        with self.assertRaises(ValueError):
            b.from_sorted_boundaries(3, False, [0])
        with self.assertRaises(ValueError):
            b.from_sorted_boundaries(3, False, [3])
        with self.assertRaises(ValueError):
            b.from_sorted([1, 1])
        with self.assertRaises(ValueError):
            b.splice(b.uniform(3), b.uniform(4), 0, 1)
        with self.assertRaises(IndexError):
            b.splice(b.uniform(3), b.uniform(3), 2, 4)


if __name__ == "__main__":
    unittest.main(verbosity=2)
