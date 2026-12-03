"""Differential tests for rank_paths.py. Run: python test_rank_paths.py."""

import random
import unittest

from rank_paths import LevelAncestor, RankPaths, identity


def direct_product(a, b, p):
    return [
        [sum(a[i][k] * b[k][j] for k in range(len(b))) % p
         for j in range(len(b[0]))]
        for i in range(len(a))
    ]


def naive(parents, labels, p, x, y):
    edges = []
    while y != x:
        edges.append(y)
        y = parents[y]
    result = identity(len(labels[0]))
    for v in reversed(edges):
        result = direct_product(result, labels[v], p)
    return result


class LevelAncestorTests(unittest.TestCase):
    def test_euler_blocks_and_ladders(self):
        rng = random.Random(62043)
        for n in [1, 2, 7, 33, 91, 667, 4161]:
            for kind in ["line", "binary", "broom", "random"]:
                parents = [-1]
                for i in range(1, n):
                    if kind == "line" or (kind == "broom" and i < n // 2):
                        parents.append(i - 1)
                    elif kind == "binary":
                        parents.append((i - 1) // 2)
                    elif kind == "broom":
                        parents.append(n // 2 - 1)
                    else:
                        parents.append(rng.randrange(i))
                oracle = LevelAncestor(parents)
                for v in (range(n) if n < 100 else rng.choices(range(n), k=300)):
                    ancestors = []
                    z = v
                    while z >= 0:
                        ancestors.append(z)
                        z = parents[z]
                    ancestors.reverse()
                    depths = (range(len(ancestors)) if len(ancestors) < 100
                              else [0, len(ancestors)-1] +
                              rng.choices(range(len(ancestors)), k=60))
                    for d in depths:
                        self.assertEqual(oracle.at_depth(v, d), ancestors[d])


class MatrixPathTests(unittest.TestCase):
    def check_all(self, parents, labels, p):
        index = RankPaths(parents, labels, p)
        for y in range(len(parents)):
            x = y
            while x != -1:
                answer = index.query(x, y)
                expected = naive(parents, labels, p, x, y)
                self.assertEqual(answer, expected)
                row = [(x + 3*i - 2*y) for i in range(len(expected))]
                self.assertEqual(index.apply(x, y, row),
                                 direct_product([row], expected, p)[0])
                x = parents[x]
        return index

    def test_mixed_ranks_and_directions(self):
        rng = random.Random(20261203)
        for p in [2, 3, 11, 101]:
            for d in range(1, 7):
                n = 34
                for kind in ["line", "branch"]:
                    parents = [-1] + [i-1 if kind == "line" else rng.randrange(i)
                                      for i in range(1, n)]
                    labels = [identity(d)]
                    for i in range(1, n):
                        a = [[rng.randrange(p) for _ in range(d)] for _ in range(d)]
                        if i % 7 == 1:
                            a = [[0] * d for _ in range(d)]
                        elif i % 4 == 1:
                            a[-1] = a[0][:] if d > 1 else [0]
                        elif i % 7 == 2:
                            a = identity(d)
                            if d > 1:
                                a[0][1] = p - 1
                        labels.append(a)
                    self.check_all(parents, labels, p)

    def test_multilevel_nonzero_path_and_invalid_direction(self):
        # Sparse rank one stays nonzero through every layer. Consecutive
        # rank-one singular edges force recursion at all padded dimensions.
        d, n, p = 6, 22, 11
        parents = [-1] + list(range(n - 2)) + [5]
        a = [[int(i == j == 0) for j in range(d)] for i in range(d)]
        labels = [identity(d)] + [a] * (n - 1)
        index = self.check_all(parents, labels, p)
        levels = 1
        sub = index
        while sub.smaller is not None:
            sub = sub.smaller
            levels += 1
        self.assertEqual(levels, d)
        self.assertEqual(index.apply(0, n-2, [2]*d), [2] + [0]*(d-1))
        with self.assertRaises(ValueError):
            index.query(n-1, n-2)

    def test_all_one_dimensional_assignments_over_f2(self):
        parents = [-1, 0, 1, 2, 1]
        for mask in range(16):
            labels = [[[1]]] + [[[(mask >> i) & 1]] for i in range(4)]
            self.check_all(parents, labels, 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
