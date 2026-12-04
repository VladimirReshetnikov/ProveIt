"""Exact finite-state checks for the paper's sampling identities.

The analytical proofs are in the paper. These checks enumerate the
Plackett--Luce subset law and its derivative using rational arithmetic.
"""
import itertools
import random
import unittest
from fractions import Fraction as Q


def pl_expectation_and_derivative(weights, cohort, k):
    """Return E|S intersect A| and d/dt at t=0 for scaling A by exp(t)."""
    weights = list(map(Q, weights))
    n = len(weights)
    group = set(cohort)
    probabilities = {0: (Q(1), Q(0))}
    for _ in range(k):
        next_layer = {}
        for mask, (p, dp) in probabilities.items():
            unused = [i for i in range(n) if not (mask >> i) & 1]
            total = sum(weights[i] for i in unused)
            deriv_total = sum(weights[i] for i in unused if i in group)
            for i in unused:
                rate = weights[i]
                drate = rate if i in group else 0
                q = rate/total
                dq = (drate*total-rate*deriv_total)/(total*total)
                child = mask | (1 << i)
                oldp, olddp = next_layer.get(child, (Q(0), Q(0)))
                next_layer[child] = (oldp+p*q, olddp+dp*q+p*dq)
        probabilities = next_layer
    assert sum(p for p, _ in probabilities.values()) == 1
    assert sum(dp for _, dp in probabilities.values()) == 0
    f = df = Q(0)
    for mask, (p, dp) in probabilities.items():
        count = sum((mask >> i) & 1 for i in group)
        f += p*count
        df += dp*count
    return f, df


class TestSampling(unittest.TestCase):
    def test_exact_logistic_derivative_bound(self):
        rng = random.Random(9181)
        cases = 0
        for n in range(2, 9):
            for _ in range(30):
                weights = [rng.randrange(1, 30) for _ in range(n)]
                group = [i for i in range(n) if rng.randrange(2)]
                k = rng.randrange(1, n)
                f, df = pl_expectation_and_derivative(weights, group, k)
                self.assertGreaterEqual(df, 0)
                self.assertLessEqual(df, f*(k-f)/k)
                cases += 1
        self.assertEqual(cases, 210)

    def test_exact_finite_change_bound(self):
        rng = random.Random(410)
        for n in range(2, 8):
            for _ in range(15):
                w = [rng.randrange(1, 15) for _ in range(n)]
                a = set(rng.sample(range(n), rng.randrange(1, n)))
                k = rng.randrange(1, n)
                f, _ = pl_expectation_and_derivative(w, a, k)
                for square_root in (2, 3):
                    multiplier = square_root**2
                    ww = [x*multiplier if i in a else x for i, x in enumerate(w)]
                    g, _ = pl_expectation_and_derivative(ww, a, k)
                    bound = k*Q(square_root-1, square_root+1)
                    self.assertLessEqual(g-f, bound)
                    self.assertLessEqual(g-f, min(k, n-k, len(a), n-len(a)))

    def test_monotone_group_membership_exhaustive_priorities(self):
        # This is deterministic and needs no probabilistic or floating-point assumption.
        n, a = 5, {1, 2, 3}
        for p in itertools.permutations(range(1, n+1)):
            for k in range(n+1):
                old = set(sorted(range(n), key=lambda i: (p[i], i))[:k])
                for factor in (Q(1, 4), Q(1, 2), Q(2), Q(4)):
                    q = [Q(x)/factor if i in a else Q(x) for i, x in enumerate(p)]
                    new = set(sorted(range(n), key=lambda i: (q[i], i))[:k])
                    if factor >= 1:
                        self.assertLessEqual(old & a, new & a)
                        self.assertLessEqual(new-a, old-a)
                    else:
                        self.assertLessEqual(new & a, old & a)
                        self.assertLessEqual(old-a, new-a)


if __name__ == "__main__":
    unittest.main()
