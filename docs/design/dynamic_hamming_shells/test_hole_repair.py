"""Run from this directory with python -m unittest -v test_hole_repair."""
import unittest

from hole_repair import PRIME, choose_repair, translations


def verify_masks(test, cert, bad_rows, bad_columns):
    copies = len(cert.shifts)
    for i, row in enumerate(cert.row_scale):
        for j, col in enumerate(cert.column_scale):
            test.assertLess(len(cert.row_holes[i]) + len(cert.column_holes[j]), copies)
            test.assertEqual(sum(w * a * b for w, a, b in zip(cert.lagrange, row, col))
                             % PRIME, 1)
            for t, (r, c) in enumerate(cert.shifts):
                test.assertEqual(row[t] == 0, r[i] in bad_rows)
                test.assertEqual(col[t] == 0, c[j] in bad_columns)


class HoleRepairTests(unittest.TestCase):
    def test_simultaneous_xor(self):
        for n in (4, 8, 16):
            bad_rows = set(range(n // 4))
            bad_columns = set(range(n // 2, 3 * n // 4))
            cert = choose_repair(translations(n, xor=True), bad_rows, bad_columns)
            verify_masks(self, cert, bad_rows, bad_columns)

    def test_rectangular_common_shift(self):
        # Z/12 acts simultaneously on Z/12 and its quotient Z/4.
        actions = [(tuple((i + s) % 12 for i in range(12)),
                    tuple((j + s) % 4 for j in range(4))) for s in range(12)]
        cert = choose_repair(actions, {0, 5, 10}, {3})
        verify_masks(self, cert, {0, 5, 10}, {3})

    def test_nonradial_circulant_and_factor_degrees(self):
        n = 16
        bad_rows, bad_columns = {0, 1, 2, 3}, {4, 6, 10, 13}
        # M[i,j] = kernel[(j-i) mod 16]; displacements 1 and -1 differ.
        kernel = {0: 2, 1: 5, 4: 7, 11: 9, 12: -2}
        matrix = [[kernel.get((j - i) % n, 0) % PRIME for j in range(n)]
                  for i in range(n)]
        self.assertNotEqual(matrix[0][1], matrix[0][-1])

        # Sparse rows of factors L and R with M=L R^T.
        left = [{i: 1} for i in range(n)]
        right = [{i: matrix[i][j] for i in range(n) if matrix[i][j]} for j in range(n)]
        # Cancelling gate pairs force genuine degree outliers at masked endpoints.
        for g in range(n, n + 16, 2):
            for i in bad_rows:
                left[i].update({g: 1, g + 1: 1})
            for j in bad_columns:
                right[j].update({g: 1, g + 1: -1})
        self.assertGreater(max(map(len, left)), 1)
        self.assertGreater(max(map(len, right)), len(kernel))
        cert = choose_repair(translations(n), bad_rows, bad_columns)
        copies = len(cert.shifts)
        new_left, new_right = [dict() for _ in range(n)], [dict() for _ in range(n)]
        for t, (r, c) in enumerate(cert.shifts):
            for i in range(n):
                a = cert.lagrange[t] * cert.row_scale[i][t] % PRIME
                if a:
                    new_left[i].update({(t, g): a * v % PRIME for g, v in left[r[i]].items()})
            for j in range(n):
                b = cert.column_scale[j][t]
                if b:
                    new_right[j].update({(t, g): b * v % PRIME for g, v in right[c[j]].items()})
        self.assertLessEqual(max(map(len, new_left)), copies)
        self.assertLessEqual(max(map(len, new_right)), copies * len(kernel))
        for i, row in enumerate(new_left):
            for j, col in enumerate(new_right):
                self.assertEqual(sum(a * col.get(g, 0) for g, a in row.items()) % PRIME,
                                 matrix[i][j])

    def test_empty_and_invalid_masks(self):
        actions = translations(4)
        cert = choose_repair(actions, set(), set())
        verify_masks(self, cert, set(), set())
        with self.assertRaises(ValueError):
            choose_repair(actions, {0, 1}, set())


if __name__ == "__main__":
    unittest.main()
