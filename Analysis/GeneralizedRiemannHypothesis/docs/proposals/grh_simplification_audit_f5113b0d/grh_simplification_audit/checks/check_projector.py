#!/usr/bin/env python3
"""Exact small finite-group checks of the hyperplane-kernel projector.

All arithmetic in the group algebra and in the construction of the projector is
rational.  No irreducible characters, Green labels, spectral tolerances, or
floating-point eigenvalues are used.  The script is a reproducible finite check,
not a substitute for the general proof in report.tex, Section 3.

Run: python check_projector.py --output projector_checks.json
Dependency: Python 3.10+ and SymPy (tested with 1.14.0).
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path

import sympy as sp


class GeneralLinearGroup:
    """GL_r(F_q), with q prime and small, represented by row-major tuples."""

    def __init__(self, q: int, r: int):
        assert sp.isprime(q) and r >= 1
        self.q, self.r = q, r
        self.one = tuple(int(i == j) for i in range(r) for j in range(r))
        self.elements: list[tuple[int, ...]] = []
        self.inverses: dict[tuple[int, ...], tuple[int, ...]] = {}
        for a in itertools.product(range(q), repeat=r * r):
            inverse = self.inverse_or_none(a)
            if inverse is not None:
                self.elements.append(a)
                self.inverses[a] = inverse
        self.index = {a: i for i, a in enumerate(self.elements)}
        self.order = len(self.elements)
        assert self.order == math.prod(q**r - q**i for i in range(r))
        self.classes: list[list[tuple[int, ...]]] = []
        self.class_of: dict[tuple[int, ...], int] = {}
        for a in self.elements:
            if a not in self.class_of:
                c = {self.mul(self.mul(g, a), self.inverses[g])
                     for g in self.elements}
                i = len(self.classes)
                self.classes.append(sorted(c))
                for b in c:
                    self.class_of[b] = i
        self.representatives = [c[0] for c in self.classes]
        self.weights = sp.diag(*(len(c) for c in self.classes))

    def mul(self, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        r, q = self.r, self.q
        return tuple(sum(a[i*r+k] * b[k*r+j] for k in range(r)) % q
                     for i in range(r) for j in range(r))

    def inverse_or_none(self, a: tuple[int, ...]) -> tuple[int, ...] | None:
        r, q = self.r, self.q
        rows = [list(a[i*r:(i+1)*r]) + [int(i == j) for j in range(r)]
                for i in range(r)]
        for j in range(r):
            pivot = next((i for i in range(j, r) if rows[i][j]), None)
            if pivot is None:
                return None
            rows[j], rows[pivot] = rows[pivot], rows[j]
            u = pow(rows[j][j], -1, q)
            rows[j] = [(u * x) % q for x in rows[j]]
            for i in range(r):
                if i != j:
                    u = rows[i][j]
                    rows[i] = [(x - u*y) % q
                               for x, y in zip(rows[i], rows[j])]
        return tuple(x for row in rows for x in row[r:])

    def projective_covectors(self) -> list[tuple[int, ...]]:
        return [v for v in itertools.product(range(self.q), repeat=self.r)
                if any(v) and next(x for x in v if x) == 1]

    def hyperplane_subgroup(self, l: tuple[int, ...], m: int):
        q, r = self.q, self.r
        powers = {pow(a, m, q) for a in range(1, q)}
        result = set()
        for u in itertools.product(range(q), repeat=r):
            determinant = (1 + sum(x*y for x, y in zip(l, u))) % q
            if determinant in powers:
                a = tuple((int(i == j) + u[i]*l[j]) % q
                          for i in range(r) for j in range(r))
                assert a in self.index
                result.add(a)
        expected = q**(r-1) * (q-1) // math.gcd(m, q-1)
        assert len(result) == expected
        assert self.one in result
        assert all(self.inverses[a] in result for a in result)
        assert all(self.mul(a, b) in result for a in result for b in result)
        return result

    def center_multiplication(self, coefficient):
        """Matrix of multiplication in basis of conjugacy-class indicators.

        The coordinates are the coefficient VALUES on classes, not coefficients
        in normalized class sums.  This explains the weighted scalar product.
        """
        c = len(self.classes)
        result = sp.zeros(c, c)
        for i, x in enumerate(self.representatives):
            for h, value in coefficient.items():
                if value:
                    j = self.class_of[self.mul(self.inverses[h], x)]
                    result[i, j] += value
        return result


def check(group: GeneralLinearGroup, m: int) -> dict:
    q, r, n = group.q, group.r, group.order
    covectors = group.projective_covectors()
    assert len(covectors) == (q**r - 1) // (q-1)
    subgroups = [group.hyperplane_subgroup(l, m) for l in covectors]

    # B is a positive scalar times the sum of the orthogonal subgroup averages.
    # Hence ker L_B equals the intersection of their kernels.
    b = {g: 0 for g in group.elements}
    for h in subgroups:
        for g in h:
            b[g] += 1
    assert all(len({b[g] for g in c}) == 1 for c in group.classes)
    cb = group.center_multiplication(b)
    basis = cb.nullspace()
    delta_one = sp.zeros(len(group.classes), 1)
    delta_one[group.class_of[group.one]] = 1
    if basis:
        k = sp.Matrix.hstack(*basis)
        e = k * (k.T * group.weights * k).inv() * k.T * group.weights * delta_one
    else:
        e = sp.zeros(len(group.classes), 1)
    coefficients = {g: e[group.class_of[g]] for g in group.elements}
    mass = coefficients[group.one]

    # Exact centrality, adjointness, idempotence, and subgroup annihilation.
    assert all(len({coefficients[g] for g in c}) == 1 for c in group.classes)
    assert all(coefficients[g] == coefficients[group.inverses[g]]
               for g in group.elements)
    ce = group.center_multiplication(coefficients)
    assert ce * e == e
    assert cb * e == sp.zeros(len(group.classes), 1)
    for h in subgroups:
        for x in group.elements:
            assert sum(coefficients[group.mul(group.inverses[a], x)]
                       for a in h) == 0

    # The positive central projector has 0 <= e(1) <= 1 and |e(g)| <= e(1).
    assert 0 <= mass <= 1
    assert all(abs(x) <= mass for x in coefficients.values())
    assert all((n*x).q == 1 for x in coefficients.values())
    rank = n*mass
    assert rank.q == 1
    d = math.gcd(m, q-1)
    bound = sp.Rational(d*(q**r-1), (q-1)**2 * q**(r-1))
    assert 0 <= 1-mass <= bound <= sp.Rational(4*d, q)

    result = {
        "q": q, "r": r, "M": m, "gcd_M_q_minus_1": d,
        "group_order": n, "conjugacy_classes": len(group.classes),
        "projective_covectors": len(covectors),
        "subgroup_order": len(subgroups[0]),
        "projector_rank": int(rank), "identity_coefficient": str(mass),
        "discarded_mass": str(1-mass), "proved_upper_bound": str(bound),
        "maximum_denominator": max(x.q for x in coefficients.values()),
        "common_denominator": int(sp.ilcm(*(x.q for x in coefficients.values())))
            if len(coefficients) > 1 else int(next(iter(coefficients.values())).q),
        "checks": {
            "all_subgroups_closed": True, "central": True, "self_adjoint": True,
            "idempotent": True, "all_subgroup_averages_annihilate": True,
            "coefficient_bound": True, "group_order_clears_denominators": True,
            "rank_union_bound": True,
        },
    }
    if r == 2 and q % 2 == 1 and m == 1:
        # An explicit obstruction to replacing the squarefree-label sector:
        # the quadratic determinant character, and its Steinberg twist, survive.
        # The Steinberg character in rank two is the permutation character on
        # P^1(F_q) minus the trivial character; this needs no character table.
        def quadratic_det(g):
            determinant = (g[0]*g[3]-g[1]*g[2]) % q
            value = pow(determinant, (q-1)//2, q)
            assert value in (1, q-1)
            return 1 if value == 1 else -1

        def fixed_projective_lines(g):
            total = 0
            for v in covectors:
                image = tuple(sum(g[i*r+j]*v[j] for j in range(r)) % q
                              for i in range(r))
                pivot = next(x for x in image if x)
                normalized = tuple((pow(pivot, -1, q)*x) % q for x in image)
                total += normalized == v
            return total

        determinant_character = {g: quadratic_det(g) for g in group.elements}
        steinberg_twist = {g: quadratic_det(g)*(fixed_projective_lines(g)-1)
                          for g in group.elements}
        assert sum(coefficients[g]*determinant_character[g]
                   for g in group.elements) == 1
        assert steinberg_twist[group.one] == q
        assert sum(x*x for x in steinberg_twist.values()) == n
        st_idem = sp.Matrix([sp.Rational(q, n)*steinberg_twist[group.inverses[g]]
                            for g in group.representatives])
        assert ce*st_idem == st_idem
        st_coefficients = {g: st_idem[group.class_of[g]] for g in group.elements}
        assert group.center_multiplication(st_coefficients)*st_idem == st_idem
        result["squarefree_sector_obstruction"] = {
            "quadratic_determinant_character_survives": True,
            "quadratic_twist_of_steinberg_survives": True,
            "steinberg_twist_degree": q,
            "steinberg_twist_regular_mass": str(sp.Rational(q*q, n)),
            "steinberg_twist_character_norm_squared": 1,
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("projector_checks.json"))
    args = parser.parse_args()
    cases = [(2, 1, (1,)), (5, 1, (1, 2, 4)), (2, 2, (1,)),
             (3, 2, (1, 2)), (2, 3, (1,)), (5, 2, (1, 2, 4))]
    results = []
    for q, r, ms in cases:
        group = GeneralLinearGroup(q, r)
        for m in ms:
            result = check(group, m)
            results.append(result)
            print(f"GL_{r}(F_{q}), M={m}: rank {result['projector_rank']}/{group.order}; "
                  f"discarded {result['discarded_mass']} <= {result['proved_upper_bound']}",
                  flush=True)
    payload = {
        "description": "Exact rational checks; no representation classification used",
        "source_pin": "f5113b0d7c580651d0850da55758e235e3ab696b",
        "sympy_version": sp.__version__, "number_of_cases": len(results),
        "results": results,
    }
    args.output.write_text(json.dumps(payload, indent=2) + "\n")


if __name__ == "__main__":
    main()
