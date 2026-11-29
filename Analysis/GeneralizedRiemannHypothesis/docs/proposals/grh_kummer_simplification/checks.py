#!/usr/bin/env python3
"""Dependency-free finite-model sanity checks for two algebraic components.

These exhaustive checks illustrate the identities and their limitations in
small finite models. They are not proofs of the general theorems, a check of
the Kummer integration, or a verification of the GRH source. General algebraic
proofs are supplied separately in the two Lean components.

Run: python components/checks.py
Optionally save exactly the same JSON: python components/checks.py --output FILE
"""

import argparse
import itertools
import json
import math
from pathlib import Path


def check(condition, description):
    if not condition:
        raise AssertionError(description)


def affine_group_check():
    p = 7
    elements = [(a, b) for a in range(1, p) for b in range(p)]
    translations = [(1, b) for b in range(p)]
    gamma = (3, 1)
    unit = (gamma[0] - 1) % p
    inverse_unit = pow(unit, -1, p)

    def mul(g, h):
        a, b = g
        c, d = h
        return (a * c % p, (b + a * d) % p)

    def inv(g):
        a, b = g
        ai = pow(a, -1, p)
        return (ai, -ai * b % p)

    def comm(g, h):
        return mul(mul(mul(g, h), inv(g)), inv(h))

    def conjugate(g, h):
        return mul(mul(g, h), inv(g))

    def c(h):
        check(h[0] == 1, "The commutator argument must lie in H")
        return h[1]

    def normalized(g):
        return inverse_unit * c(comm(gamma, g)) % p

    for g, h in itertools.product(elements, repeat=2):
        check(comm(g, h)[0] == 1, "Every commutator is a translation")
        check(
            normalized(mul(g, h))
            == (normalized(g) + g[0] * normalized(h)) % p,
            "The normalized commutator formula is a cocycle",
        )
    for h, k in itertools.product(translations, repeat=2):
        check(c(mul(h, k)) == (c(h) + c(k)) % p, "Additivity on H")
    for g, h in itertools.product(elements, translations):
        check(c(conjugate(g, h)) == g[0] * c(h) % p, "Equivariance on H")
    for g in elements:
        a, b = g
        expected = (b + (1 - a) * inverse_unit) % p
        check(normalized(g) == expected, "Closed formula b+(1-a)/2")
    for h in translations:
        check(normalized(h) == c(h), "Restriction agrees with c")
    check(normalized(gamma) == 0, "Normalization at gamma")

    # Translation t=(1,1) and dilation s=(3,0) generate the group. For an
    # extension of c, b(t)=1 is fixed and b(s) has seven possible values.
    # The decomposition (a,b)=t^b s^i gives each candidate function below.
    powers = [pow(3, i, p) for i in range(p - 1)]
    check(len(set(powers)) == p - 1, "3 generates F_7^x")
    index = {a: i for i, a in enumerate(powers)}
    geometric = [sum(pow(3, j, p) for j in range(i)) % p for i in range(p - 1)]
    cocycle_candidates = 0
    normalized_candidates = []
    for value_on_dilation in range(p):
        values = {
            (a, b): (b + geometric[index[a]] * value_on_dilation) % p
            for a, b in elements
        }
        for g, h in itertools.product(elements, repeat=2):
            check(
                values[mul(g, h)] == (values[g] + g[0] * values[h]) % p,
                "Every generator candidate satisfies the cocycle identity",
            )
        for h in translations:
            check(values[h] == c(h), "Every generator candidate extends c")
        cocycle_candidates += 1
        if values[gamma] == 0:
            normalized_candidates.append(value_on_dilation)
            check(
                all(values[g] == normalized(g) for g in elements),
                "The normalized generator candidate agrees with the formula",
            )
    check(len(normalized_candidates) == 1, "Unique normalized generator candidate")
    return {
        "group": "AGL(1,Z/7)",
        "group_elements": len(elements),
        "translation_subgroup_elements": len(translations),
        "gamma": list(gamma),
        "unit_chi_gamma_minus_one": unit,
        "inverse_unit": inverse_unit,
        "commutator_membership_checks": len(elements) ** 2,
        "homomorphism_checks_on_H": len(translations) ** 2,
        "conjugation_equivariance_checks": len(elements) * len(translations),
        "normalized_cocycle_pair_checks": len(elements) ** 2,
        "closed_formula_checks": len(elements),
        "restriction_checks": len(translations),
        "normalization_checks": 1,
        "generator_candidates_checked": cocycle_candidates,
        "candidate_cocycle_pair_checks": cocycle_candidates * len(elements) ** 2,
        "candidate_restriction_checks": cocycle_candidates * len(translations),
        "normalized_candidates": len(normalized_candidates),
        "normalized_candidate_value_on_dilation": normalized_candidates[0],
    }


def vector_ops(modulus):
    def add(v, w):
        return ((v[0] + w[0]) % modulus, (v[1] + w[1]) % modulus)

    def sub(v, w):
        return ((v[0] - w[0]) % modulus, (v[1] - w[1]) % modulus)

    def scale(a, v):
        return (a * v[0] % modulus, a * v[1] % modulus)

    def apply(matrix, v):
        p, q, r, s = matrix
        return ((p * v[0] + q * v[1]) % modulus,
                (r * v[0] + s * v[1]) % modulus)

    return add, sub, scale, apply


def eigenlift_check():
    modulus = 9
    add, sub, scale, apply = vector_ops(modulus)
    vectors = list(itertools.product(range(modulus), repeat=2))
    defects = [(k, 0) for k in range(modulus)]
    counts = {
        "unit_gap_parameter_cases": 0,
        "vector_cases": 0,
        "kernel_annihilation_checks": 0,
        "representative_independence_checks": 0,
        "same_coset_checks": 0,
        "exact_eigenvector_checks": 0,
        "uniqueness_candidates_tested": 0,
        "unique_eigenlifts_confirmed": 0,
    }
    for a, t, lam in itertools.product(range(modulus), repeat=3):
        gap = (lam - a) % modulus
        if math.gcd(gap, modulus) != 1:
            continue
        inverse_gap = pow(gap, -1, modulus)
        matrix = (a, t, 0, lam)

        def project(z):
            return scale(inverse_gap, sub(apply(matrix, z), scale(a, z)))

        counts["unit_gap_parameter_cases"] += 1
        for k in defects:
            check(project(k) == (0, 0), "The projector kills the defect module")
            counts["kernel_annihilation_checks"] += 1
        for z in vectors:
            pz = project(z)
            counts["vector_cases"] += 1
            check(sub(pz, z)[1] == 0, "The projector preserves the coset")
            counts["same_coset_checks"] += 1
            check(apply(matrix, pz) == scale(lam, pz), "Projected vector is an eigenvector")
            counts["exact_eigenvector_checks"] += 1
            solutions = []
            for k in defects:
                y = add(z, k)
                check(project(y) == pz, "Independence of the representative")
                counts["representative_independence_checks"] += 1
                counts["uniqueness_candidates_tested"] += 1
                if apply(matrix, y) == scale(lam, y):
                    solutions.append(y)
            check(solutions == [pz], "Unique exact eigenvector in the coset")
            counts["unique_eigenlifts_confirmed"] += 1

    # Test the simultaneous-eigenrelation statement for every matrix commuting
    # with one non-diagonal T, every vector and every proposed eigenvalue.
    a, t, lam = 1, 2, 5
    matrix = (a, t, 0, lam)
    inverse_gap = pow((lam - a) % modulus, -1, modulus)

    def project(z):
        return scale(inverse_gap, sub(apply(matrix, z), scale(a, z)))

    basis = [(1, 0), (0, 1)]
    matrices_examined = 0
    commuting_matrices = 0
    relation_tests = 0
    applicable_relations = 0
    for other in itertools.product(range(modulus), repeat=4):
        matrices_examined += 1
        if not all(apply(other, apply(matrix, v)) == apply(matrix, apply(other, v)) for v in basis):
            continue
        commuting_matrices += 1
        for z, scalar in itertools.product(vectors, range(modulus)):
            relation_tests += 1
            if sub(apply(other, z), scale(scalar, z))[1] != 0:
                continue
            applicable_relations += 1
            check(
                apply(other, project(z)) == scale(scalar, project(z)),
                "A commuting eigenrelation modulo K becomes exact",
            )
    return {
        "ring": "Z/9",
        "module": "(Z/9)^2",
        "defect_submodule": "(Z/9)e1",
        "family": "T=[[a,t],[0,lambda]], gcd(lambda-a,9)=1",
        **counts,
        "commuting_operator_fixed_T": [[a, t], [0, lam]],
        "matrices_examined_for_commutation": matrices_examined,
        "commuting_matrices": commuting_matrices,
        "commuting_eigenrelation_hypotheses_tested": relation_tests,
        "applicable_commuting_eigenrelations_checked": applicable_relations,
    }


def nonunit_gap_counterexample():
    modulus = 4
    _, _, scale, apply = vector_ops(modulus)
    a, lam = 1, 3
    coset = [(k, 1) for k in range(modulus)]
    matrix = (1, 1, 0, 3)
    solutions = [v for v in coset if apply(matrix, v) == scale(lam, v)]
    check(math.gcd(lam - a, modulus) != 1, "The scalar gap is not a unit")
    check(solutions == [], "The coset has no eigenlift without the unit hypothesis")
    diagonal = (1, 0, 0, 3)
    diagonal_solutions = [v for v in coset if apply(diagonal, v) == scale(lam, v)]
    check(diagonal_solutions == [(0, 1), (2, 1)], "Uniqueness can also fail without a unit gap")
    return {
        "ring": "Z/4",
        "T": [[1, 1], [0, 3]],
        "a": a,
        "lambda": lam,
        "gap": (lam - a) % modulus,
        "coset": "e2 + (Z/4)e1",
        "candidates_examined": len(coset),
        "eigenlifts_found": len(solutions),
        "additional_nonuniqueness_T": [[1, 0], [0, 3]],
        "additional_nonuniqueness_solutions": [list(v) for v in diagonal_solutions],
    }


def restriction_kernel_counterexample():
    ell = 3
    order = ell * ell
    group = range(order)
    subgroup = list(range(0, order, ell))
    nonzero_maps_killed = 0
    homomorphism_checks = 0
    restriction_checks = 0
    for slope in range(ell):
        def hom(x):
            return slope * x % ell

        for x, y in itertools.product(group, repeat=2):
            check(hom((x + y) % order) == (hom(x) + hom(y)) % ell,
                  "The model map is a homomorphism")
            homomorphism_checks += 1
        for h in subgroup:
            check(hom(h) == 0, "Restriction to ell times the cyclic group is zero")
            restriction_checks += 1
        if any(hom(g) != 0 for g in group):
            nonzero_maps_killed += 1
    check(nonzero_maps_killed == ell - 1, "Restriction kills nonzero homomorphisms")
    return {
        "ell": ell,
        "group": "Z/9",
        "subgroup": subgroup,
        "coefficients": "Z/3 with trivial action",
        "homomorphisms_examined": ell,
        "homomorphism_pair_checks": homomorphism_checks,
        "restriction_checks": restriction_checks,
        "nonzero_homomorphisms_with_zero_restriction": nonzero_maps_killed,
        "interpretation": "Finite model of information lost when only a Frobenius multiple is known",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Also write the JSON result to this file")
    args = parser.parse_args()
    result = {
        "status": "pass",
        "scope": "Finite-model sanity checks only; not general proofs, Kummer integration, or a GRH build",
        "affine_commutator_descent": affine_group_check(),
        "torsion_eigenlift": eigenlift_check(),
        "nonunit_gap_counterexample": nonunit_gap_counterexample(),
        "local_restriction_kernel_model": restriction_kernel_counterexample(),
    }
    output = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output is not None:
        args.output.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
