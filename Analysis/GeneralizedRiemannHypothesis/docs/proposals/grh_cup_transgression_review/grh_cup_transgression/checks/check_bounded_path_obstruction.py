#!/usr/bin/env python3
"""Exact Laurent-polynomial checks for bounded_path_obstruction.md.

Laurent polynomials over F2 are encoded by finite sets of nonzero exponents.
The mathematical proof handles all Laurent series. These checks verify the
displayed finite-coefficient identities on a 1024-element sample and the
explicit obstruction witness; they do not discretize the entire infinite Q.
"""

import argparse
import itertools
import json
from pathlib import Path


empty = frozenset()


def shift(p, n):
    return frozenset(i + n for i in p)


def principal(p):
    return frozenset(i for i in p if i < 0)


def add(q, r):
    return q[0] ^ r[0], q[1] ^ r[1]


def D(q):
    return principal(shift(q[0], 1)), shift(q[1], 1)


def phi(q):
    return add(q, D(q))


def N(q):
    return principal(shift(q[1], -1)), empty


def s(q):
    return add(q, N(q))


zero = (empty, empty)
e = (frozenset({-1}), empty)
u = (empty, frozenset({0}))


def B(q, v):
    return q if v % 2 else zero


def subsets(exponents):
    exponents = tuple(exponents)
    return [frozenset(x for x, bit in zip(exponents, bits) if bit)
            for bits in itertools.product(range(2), repeat=len(exponents))]


ts = subsets(range(-3, 0))
ls = subsets(range(-3, 4))
sample = list(itertools.product(ts, ls))
checks = []


def check(name, statement):
    assert statement, name
    checks.append({"name": name, "result": "PASS"})


check("all_elements_killed_by_two", all(add(q, q) == zero for q in sample))
check("N_squared_zero_and_s_squared_identity", all(N(N(q)) == zero and s(s(q)) == q for q in sample))
check("D_and_phi_commute_with_s", all(D(s(q)) == s(D(q)) and phi(s(q)) == s(phi(q)) for q in sample))
check("division_by_t_right_inverse", all(
    D((shift(q[0], -1), shift(q[1], -1))) == q for q in sample))
check("kernel_D_sample_is_A", {q for q in sample if D(q) == zero} == {zero, e})


def inverse_one_plus_t_on_T(t):
    total = empty
    current = t
    while current:
        total ^= current
        current = principal(shift(current, 1))
    return total


check("phi_inverse_on_principal_parts", all(
    phi((inverse_one_plus_t_on_T(t), empty)) == (t, empty) for t in ts))
check("formal_geometric_inverse_coefficients", all(
    frozenset(range(n + 1)) ^ shift(frozenset(range(n + 1)), 1) == frozenset({0, n + 1})
    for n in range(9)))
check("pairing_G_and_phi_equivariant", all(
    B(s(q), v) == s(B(q, v)) and B(phi(q), v) == phi(B(q, v))
    for q in sample for v in range(2)))
check("cocycle_a_frobenius_fixed", s(e) == e and phi(e) == e)
check("translated_cocycle_zero", add(e, add(s(u), u)) == zero)
check("H_bounds_cup_in_Q", add(s(u), u) == e and e != zero)
check("defect_has_nonzero_t_coefficient", D(u) == (empty, frozenset({1})))
check("zero_cochain_corrections_have_zero_second_component", all(N(q)[1] == empty for q in sample))

# For every Laurent series, N(z)=0 iff its second component belongs to t*O.
# These finite-coefficient checks exercise that exact condition. The proof in
# the notes then shows D*z has second component in t^2*O, hence no t coefficient.
check("one_cocycle_condition_and_obstruction_coefficient", all(
    (N(z) == zero) == all(i >= 1 for i in z[1])
    and (N(z) != zero or 1 not in D(z)[1]) for z in sample))
check("safe_horizontal_identity", all(B(q, 1) == q for q in sample))
check("phi_fixed_endpoints_fail_cup_safety", all(
    B(add(e, N(q)), 1) == e for q in sample if phi(q) == q))
check("frob_start_distinct_from_endpoint", phi(u) != u)

# A-valued cochains are finite: every possible normalized A primitive has
# zero (s,s) differential, since s acts trivially and A has characteristic 2.
check("no_normalized_A_primitive", all(add(s(k), k) == zero != e for k in [zero, e]))

result = {
    "status": "PASS",
    "kind": "exact Laurent-polynomial and coefficient checks supporting the general Laurent-series proof",
    "checks": checks,
    "check_count": len(checks),
    "sample_Q_elements": len(sample),
    "sample_T_exponents": [-3, -2, -1],
    "sample_L_exponents": [-3, -2, -1, 0, 1, 2, 3],
    "obstruction": "DH(s) has second component t; D of any 1-cocycle has second component in t^2*F2[[t]]",
    "scope": "The notes prove the assertions for all Laurent series; finite sampling is supplementary and is not a complete model of Q or actual crystalline source data."
}

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(data)
    print(data, end="")
