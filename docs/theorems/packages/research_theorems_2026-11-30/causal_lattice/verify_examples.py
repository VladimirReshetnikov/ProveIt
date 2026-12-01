#!/usr/bin/env python3
"""Exact reference implementation and finite checks for integer causal recovery.

Python 3 standard library only. All algebra uses fractions.Fraction.
This is the classical algorithm proved in causal_lattice.tex, not an
implementation of the imported quantum lattice decomposition theorem.
"""

from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
import json
import random


def matrix(rows):
    return [[Q(x) for x in row] for row in rows]


def eye(n):
    return matrix([[int(i == j) for j in range(n)] for i in range(n)])


def transpose(a):
    return [list(row) for row in zip(*a)]


def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), Q(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def sub(a, b):
    return [[x - y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def diagonal(d):
    return [[d[i] if i == j else Q(0) for j in range(len(d))]
            for i in range(len(d))]


def inverse(a):
    n = len(a)
    aug = [row[:] + ident for row, ident in zip(a, eye(n))]
    for j in range(n):
        p = next((i for i in range(j, n) if aug[i][j]), None)
        if p is None:
            raise ValueError("singular matrix")
        aug[j], aug[p] = aug[p], aug[j]
        scale = aug[j][j]
        aug[j] = [x / scale for x in aug[j]]
        for i in range(n):
            if i != j:
                scale = aug[i][j]
                aug[i] = [x - scale * y for x, y in zip(aug[i], aug[j])]
    return [row[n:] for row in aug]


def determinant(a):
    a = [row[:] for row in a]
    out = Q(1)
    for j in range(len(a)):
        p = next((i for i in range(j, len(a)) if a[i][j]), None)
        if p is None:
            return Q(0)
        if p != j:
            a[j], a[p] = a[p], a[j]
            out = -out
        pivot = a[j][j]
        out *= pivot
        for i in range(j + 1, len(a)):
            scale = a[i][j] / pivot
            for k in range(j + 1, len(a)):
                a[i][k] -= scale * a[j][k]
    return out


def covariance(b, variances):
    a = inverse(sub(eye(len(b)), b))
    return mul(mul(a, diagonal(list(map(Q, variances)))), transpose(a))


def recover_integer_dag(sigma):
    """Return (B, D, topological_order), or raise ValueError if not in the class.

    The input must be symmetric positive definite and rational. Positivity is
    verified during elimination; the absence of an integral normalized column
    rejects membership in the integer acyclic model class.
    """
    s = matrix(sigma)
    n = len(s)
    if n == 0 or any(len(row) != n for row in s) or s != transpose(s):
        raise ValueError("a nonempty symmetric square matrix is required")
    remaining = list(range(n))
    order, pivots, multipliers = [], [], {}
    while remaining:
        if any(s[i][i] <= 0 for i in range(len(s))):
            raise ValueError("matrix is not positive definite")
        roots = [r for r in range(len(s))
                 if all((s[i][r] / s[r][r]).denominator == 1
                        for i in range(len(s)))]
        if not roots:
            raise ValueError("no integer acyclic covariance representation")
        r = roots[0]
        label = remaining[r]
        pivot = s[r][r]
        keep = [i for i in range(len(s)) if i != r]
        for i in keep:
            multipliers[(remaining[i], label)] = s[i][r] / pivot
        order.append(label)
        pivots.append(pivot)
        s = [[s[i][j] - s[i][r] * s[r][j] / pivot for j in keep]
             for i in keep]
        remaining = [remaining[i] for i in keep]
    l = eye(n)
    for i in range(n):
        for j in range(i):
            l[i][j] = multipliers[(order[i], order[j])]
    b_ordered = sub(eye(n), inverse(l))
    b = matrix([[0] * n for _ in range(n)])
    d = [Q(0)] * n
    for i in range(n):
        d[order[i]] = pivots[i]
        for j in range(n):
            b[order[i]][order[j]] = b_ordered[i][j]
    assert covariance(b, d) == matrix(sigma)
    assert all(x.denominator == 1 for row in b for x in row)
    return b, d, order


def round_known_denominator(estimate, q):
    """Recover the grid covariance when every entry error is < 1/(2q).

    This function cannot verify that statistical accuracy assumption from the
    estimate alone. The paper supplies a sufficient Gaussian sample bound.
    """
    if not isinstance(q, int) or q < 1:
        raise ValueError("q must be a positive integer")
    return [[Q((q * Q(x) + Q(1, 2)) // 1, q) for x in row]
            for row in estimate]


def permute_model(b, d, p):
    return ([[b[p[i]][p[j]] for j in range(len(p))] for i in range(len(p))],
            [d[p[i]] for i in range(len(p))])


def is_signed_permutation(f):
    n = len(f)
    return (all(sum(x != 0 for x in row) == 1 for row in f)
            and all(sum(f[i][j] != 0 for i in range(n)) == 1 for j in range(n))
            and all(x in (Q(-1), Q(0), Q(1)) for row in f for x in row))


def hadamard_ratio(f, d):
    gram = mul(mul(f, diagonal(d)), transpose(f))
    out = Q(1)
    for i in range(len(f)):
        out *= gram[i][i] / d[i]
    return out


def serialize(x):
    if isinstance(x, Q):
        return str(x)
    if isinstance(x, list):
        return [serialize(v) for v in x]
    if isinstance(x, dict):
        return {k: serialize(v) for k, v in x.items()}
    return x


def run_checks():
    # The non-root of smallest marginal variance, with exact path cancellation.
    b = matrix([[0, 0, 0], [1, 0, 0], [1, -1, 0]])
    d = list(map(Q, [1000, 1, 1]))
    sigma = covariance(b, d)
    out_b, out_d, order = recover_integer_dag(sigma)
    assert out_b == b and out_d == d and order == [0, 1, 2]
    assert sigma[0][2] == 0 and sigma[2][2] < sigma[0][0]

    # Every signed/zero three-node ordered DAG, all label permutations,
    # and several unequal/rational variance profiles.
    profiles = [[Q(1), Q(2), Q(3)], [Q(1000), Q(1), Q(1)],
                [Q(1, 3), Q(5, 7), Q(11, 13)]]
    dag_checks = 0
    for x, y, z in product([-1, 0, 1], repeat=3):
        base = matrix([[0, 0, 0], [x, 0, 0], [y, z, 0]])
        for p in permutations(range(3)):
            for profile in profiles:
                bp, dp = permute_model(base, profile, p)
                br, dr, _ = recover_integer_dag(covariance(bp, dp))
                assert br == bp and dr == dp
                dag_checks += 1

    rng = random.Random(20261130)
    random_checks = 0
    for n in range(1, 9):
        for _ in range(20):
            base = matrix([[rng.randrange(-4, 5) if j < i else 0
                            for j in range(n)] for i in range(n)])
            variances = [Q(rng.randrange(1, 20), rng.randrange(1, 20))
                         for _ in range(n)]
            p = list(range(n))
            rng.shuffle(p)
            bp, dp = permute_model(base, variances, p)
            br, dr, _ = recover_integer_dag(covariance(bp, dp))
            assert br == bp and dr == dp
            random_checks += 1

    # Rational covariance outside the model class: both possible slopes are 1/2.
    rejected = matrix([[1, Q(1, 2)], [Q(1, 2), 1]])
    try:
        recover_integer_dag(rejected)
    except ValueError:
        pass
    else:
        raise AssertionError("nonmember was accepted")

    unimodular = []
    for entries in product(range(-4, 5), repeat=4):
        f = matrix([entries[:2], entries[2:]])
        if abs(determinant(f)) == 1:
            unimodular.append(f)
    gap_checks = 0
    for f in unimodular:
        for profile in [[Q(1), Q(1)], [Q(1), Q(3)], [Q(1, 7), Q(13, 5)]]:
            ratio = hadamard_ratio(f, profile)
            kappa = max(profile) / min(profile)
            if is_signed_permutation(f):
                assert ratio == 1
            else:
                assert ratio >= 1 + 1 / kappa
            gap_checks += 1
    sharp_f = matrix([[1, 0], [1, 1]])
    sharp_d = [Q(1), Q(7)]
    assert hadamard_ratio(sharp_f, sharp_d) == Q(8, 7)

    # A genuinely off-diagonal relative perturbation; all bounded competitors
    # still have larger product variance than the correct source basis.
    kappa = Q(4)
    epsilon = Q(1, 8 * 2 * 4)
    perturbed = matrix([[1, 2 * epsilon], [2 * epsilon, 4]])
    true_product = perturbed[0][0] * perturbed[1][1]
    stability_checks = 0
    for f in unimodular:
        if not is_signed_permutation(f):
            transformed = mul(mul(f, perturbed), transpose(f))
            assert transformed[0][0] * transformed[1][1] > true_product
            stability_checks += 1

    # Rational coefficient ambiguity outside the integer class.
    s_ambiguous = matrix([[1, 1], [1, 2]])
    forward = matrix([[0, 0], [1, 0]])
    backward = matrix([[0, Q(1, 2)], [0, 0]])
    assert covariance(forward, [1, 1]) == s_ambiguous
    assert covariance(backward, [Q(1, 2), 2]) == s_ambiguous

    # Known-denominator rounding restores the exact covariance and model.
    grid_d = [Q(1, 7), Q(2, 7), Q(5, 7)]
    grid_sigma = covariance(b, grid_d)
    estimate = [row[:] for row in grid_sigma]
    for i in range(3):
        for j in range(i + 1):
            noise = Q(rng.randrange(-20, 21), 700)
            estimate[i][j] += noise
            if i != j:
                estimate[j][i] += noise
    rounded = round_known_denominator(estimate, 7)
    assert rounded == grid_sigma
    rounded_b, rounded_d, _ = recover_integer_dag(rounded)
    assert rounded_b == b and rounded_d == grid_d

    return {"status": "all exact checks passed",
            "exhaustive_three_node_models_with_relabelings": dag_checks,
            "random_models": random_checks,
            "unimodular_matrices": len(unimodular),
            "sharp_gap_checks": gap_checks,
            "stability_checks": stability_checks,
            "known_denominator_rounding_check": "passed",
            "cancellation_example": {"B": b, "D": d, "Sigma": sigma,
                                     "recovered_order_zero_based": order},
            "sharp_gap_example": {"F": sharp_f, "D": sharp_d,
                                  "ratio": Q(8, 7)},
            "notes": "Finite checks accompany proofs; no quantum algorithm or Lean proof is claimed."}


if __name__ == "__main__":
    report = json.dumps(serialize(run_checks()), indent=2)
    Path(__file__).with_name("verification.json").write_text(report + "\n")
    print(report)
