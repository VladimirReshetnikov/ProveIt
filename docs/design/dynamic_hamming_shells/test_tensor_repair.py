"""Exact three-leg hole repair on a cyclic trilinear form over F_65537."""

from math import comb
import unittest

from hole_repair import PRIME


class TensorRepairTests(unittest.TestCase):
    def test_three_masked_legs(self):
        n = 11
        # All three coordinates shift together in Z/11. Their differences
        # still distinguish the nonzero coefficients of this trilinear form.
        def coefficient(i, j, k):
            a, b = (j - i) % n, (k - i) % n
            return 0 if (a + b) % 3 == 0 else 1 + n * a + b

        holes = ({0, 3}, {2, 4, 9}, {1, 7})
        # With all 11 translations, each endpoint is missing in exactly as
        # many copies as the size of its leg's mask. Degree sum is 7 < 11.
        nodes = range(1, n + 1)
        scales = []
        for mask in holes:
            leg = []
            for endpoint in range(n):
                roots = [t for t in nodes if (endpoint + t - 1) % n in mask]
                values = []
                for t in nodes:
                    value = 1
                    for root in roots:
                        value = value * (1 - t * pow(root, -1, PRIME)) % PRIME
                    values.append(value)
                leg.append(values)
            scales.append(leg)

        weights = [(-1) ** (t - 1) * comb(n, t) for t in nodes]
        for i in range(n):
            for j in range(n):
                for k in range(n):
                    contributions = []
                    for shift in range(n):
                        a, b, c = ((x + shift) % n for x in (i, j, k))
                        scale = (weights[shift] * scales[0][i][shift] *
                                 scales[1][j][shift] * scales[2][k][shift]) % PRIME
                        missing = a in holes[0] or b in holes[1] or c in holes[2]
                        self.assertEqual(scale == 0, missing)
                        source = 0 if missing else coefficient(a, b, c)
                        contributions.append(source * scale % PRIME)
                    target = coefficient(i, j, k)
                    self.assertEqual(sum(contributions) % PRIME, target)
                    if target:
                        self.assertGreater(sum(bool(x) for x in contributions), 1)


if __name__ == "__main__":
    unittest.main()
