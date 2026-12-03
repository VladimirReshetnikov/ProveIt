#!/usr/bin/env python3
"""Exact finite checks for gaussian_moment_hierarchy.tex.

Standard-library only. Gaussian quadrature moments are obtained independently
from a finite rational Jacobi matrix; no numerical root finding is used.
These checks supplement the manuscript's proofs and are not formal proofs.
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import comb
from pathlib import Path
import json
import random


def gaussian_moment(k):
    if k % 2:
        return F(0)
    out = 1
    for j in range(1, k, 2):
        out *= j
    return F(out)


def jacobi_moments(order, max_degree):
    """Moments of order-node Gauss-Legendre quadrature for dt/2.

    Monic Legendre polynomials obey p_(j+1)=t p_j-beta_j p_(j-1),
    beta_j=j^2/(4j^2-1). The (0,0) entries of powers of the resulting
    rational Jacobi matrix are its quadrature moments.
    """
    row = [F(1)] + [F(0)] * (order - 1)
    answer = []
    for power in range(max_degree + 1):
        answer.append(row[0])
        nxt = [F(0)] * order
        for j, value in enumerate(row):
            if j + 1 < order:
                nxt[j + 1] += value * F((j + 1) ** 2, 4 * (j + 1) ** 2 - 1)
            if j:
                nxt[j - 1] += value
        row = nxt
    return answer


def legendre_quadrature_checks(max_level=16):
    output = []
    for level in range(1, max_level + 1):
        size = 2 * level
        moments = jacobi_moments(size, 4 * level)
        for k in range(4 * level):
            expected = F(0) if k % 2 else F(1, k + 1)
            assert moments[k] == expected, (level, k, moments[k], expected)
        leading = F(comb(4 * level, 2 * level), 2 ** (2 * level))
        rho = F(1) / leading ** 2
        defect = F(1, 4 * level + 1) - moments[4 * level]
        assert defect == rho / (4 * level + 1)
        for j in range(2 * level):
            weighted = gaussian_moment(2 * j + 2) * moments[2 * j]
            assert weighted == gaussian_moment(2 * j)
        first_weighted = gaussian_moment(4 * level + 2) * moments[4 * level]
        assert first_weighted == gaussian_moment(4 * level) * (1 - rho)
        output.append({
            "L": level,
            "exact_joint_degree_below": 4 * level,
            "rho": str(rho),
            "first_quadrature_defect": str(defect),
            "status": "PASS (exact rational arithmetic)",
        })
    return output


def permanent_by_permutations(a):
    n = len(a)
    total = F(0)
    for p in permutations(range(n)):
        term = F(1)
        for i in range(n):
            term *= a[i][p[i]]
        total += term
    return total


def permanent_by_ryser(a):
    n = len(a)
    total = F(0)
    for mask in range(1 << n):
        term = F((-1) ** (n - mask.bit_count()))
        for row in a:
            term *= sum((row[j] for j in range(n) if mask >> j & 1), F(0))
        total += term
    return total


def monomials_of_degree_at_most(dimension, degree):
    if dimension == 1:
        for k in range(degree + 1):
            yield (k,)
        return
    for k in range(degree + 1):
        for tail in monomials_of_degree_at_most(dimension - 1, degree - k):
            yield (k,) + tail


def assignment_expansion(a):
    n = len(a)
    result = []
    for assignment in product(range(n), repeat=n):
        coefficient = F(1, n ** n)
        exponents = [1] * n
        for i, j in enumerate(assignment):
            coefficient *= a[i][j]
            exponents[j] += 1
        result.append((coefficient, tuple(exponents)))
    return result


def finite_filter_checks():
    rng = random.Random(122026)
    cases = [(1, 1), (2, 1), (3, 1), (4, 1), (2, 2), (2, 3)]
    output = []
    for n, level in cases:
        d = 2 * level
        dim = n * d
        a = [[F(rng.randint(-3, 3), 3) for _ in range(n)] for _ in range(n)]
        if permanent_by_permutations(a) == 0:
            a = [[F(1) if i == j else F(1, 3) for j in range(n)] for i in range(n)]
        perm = permanent_by_permutations(a)
        assert perm == permanent_by_ryser(a)
        expanded = assignment_expansion(a)
        if level <= 2:
            monomials = list(monomials_of_degree_at_most(dim, 4 * level - 1))
        else:
            monomials = [(0,) * dim]
            for _ in range(400):
                exponents = [0] * dim
                for _ in range(rng.randrange(4 * level)):
                    exponents[rng.randrange(dim)] += 1
                monomials.append(tuple(exponents))
        for b in monomials:
            normal_gaussian = F(1)
            for value in b:
                normal_gaussian *= gaussian_moment(value)
            actual = F(0)
            for coefficient, feature_exp in expanded:
                # Oddness is checked coordinate by coordinate, independently
                # of the paired-block proof in the manuscript.
                killed = any((feature_exp[j] + b[j * d + k]) % 2
                             for j in range(n) for k in range(d))
                if killed:
                    continue
                assert all(e == 2 for e in feature_exp), (n, level, b, feature_exp)
                actual += coefficient * normal_gaussian
            expected = perm * normal_gaussian / n ** n
            assert actual == expected, (n, level, b, actual, expected)
        # First designated moment: even coordinate exponent cannot repair
        # an odd feature exponent in any block.
        moments = jacobi_moments(2 * level, 4 * level)
        weighted_first = gaussian_moment(4 * level + 2) * moments[4 * level]
        leading = F(comb(4 * level, 2 * level), 2 ** (2 * level))
        rho = 1 / leading ** 2
        first = F(0)
        b = (4 * level,) + (0,) * (dim - 1)
        for coefficient, feature_exp in expanded:
            if any((feature_exp[j] + b[j * d + k]) % 2
                   for j in range(n) for k in range(d)):
                continue
            assert all(e == 2 for e in feature_exp)
            first += coefficient * weighted_first
        assert first == perm * gaussian_moment(4 * level) * (1 - rho) / n ** n
        output.append({
            "n": n, "L": level, "dimension": dim,
            "monomials_checked": len(monomials),
            "assignments_per_expansion": n ** n,
            "permanent": str(perm),
            "status": "PASS (exact rational arithmetic)",
        })
    return output


def precision_checks():
    records = []
    for n in range(1, 8):
        for level in range(1, 7):
            eta = F(1, 3)
            d = 2 * level
            m = 2 * n
            delta = eta / (4 * m * m * d)
            scale = 16 * (2 ** (6 * level) * (level + 1) ** 2) ** 5
            lam = delta / (n ** n * scale ** (2 * d * n))
            rho = F(2 ** (4 * level), comb(4 * level, 2 * level) ** 2)
            # Use all-one matrices for the largest permanent in the cube.
            perm = 1
            for j in range(1, n + 1):
                perm *= j
            z = 1 + lam * perm
            target = 1 - rho + rho / z
            assert (z - 1) / lam == perm
            assert (rho / (target - 1 + rho) - 1) / lam == perm
            for direction in [-1, 1]:
                z_approx = z + direction * lam / 4
                assert abs((z_approx - 1) / lam - perm) <= F(1, 4)
                t_approx = target + direction * rho * lam / 16
                recovered = (rho / (t_approx - 1 + rho) - 1) / lam
                assert abs(recovered - perm) < F(1, 8)
            records.append({"n": n, "L": level, "status": "PASS"})
    return records


def derivative_bound_checks():
    # Exact coarse bounds used after the analytic Gaussian-tail estimate.
    # sqrt(2)<3/2 and sqrt(6)<5/2 supply rational upper bounds.
    for level in range(1, 101):
        e = F(1, 2 ** (6 * level) * (level + 1) ** 2)
        scale = 16 / e ** 5
        assert 2 / e ** 2 <= scale
        assert 3 / e ** 3 <= scale
        # The proof's second derivative prefactor is <14, then e^-17/4
        # is bounded by e^-5 because 0<e<=1.
        assert F(9, 4) + F(45, 4) < 16
    return {"levels_checked": 100, "status": "PASS (exact coarse bounds)"}


def main():
    result = {
        "verification_type": "Finite exact checks; not a machine-checked proof",
        "quadrature_and_first_defect": legendre_quadrature_checks(),
        "permanent_filter": finite_filter_checks(),
        "inverse_and_precision": precision_checks(),
        "derivative_bound_constants": derivative_bound_checks(),
        "all_checks": "PASS",
    }
    destination = Path(__file__).resolve().with_name("results.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "all_checks": result["all_checks"],
        "quadrature_levels": len(result["quadrature_and_first_defect"]),
        "filter_cases": len(result["permanent_filter"]),
        "monomials_checked": sum(x["monomials_checked"] for x in result["permanent_filter"]),
        "precision_cases": len(result["inverse_and_precision"]),
        "output": str(destination),
    }, indent=2))


if __name__ == "__main__":
    main()
