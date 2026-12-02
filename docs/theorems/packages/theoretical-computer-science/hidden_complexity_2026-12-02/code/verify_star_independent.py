#!/usr/bin/env python3
"""Independent exact finite audit of the star-wire SAT construction.

Standard library only. Signed pairs are evaluated numerically with Fraction;
no floating point, symbolic polynomial package, or shared compiler code is used.
These finite checks audit construction identities and rational gap certificates,
not the imported tensor-spectrum statements or complexity-class conclusions.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
import json


def pair_add(a, b):
    return a[0] + b[0], a[1] + b[1]


def pair_mul(a, b):
    return a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def pair_product(items):
    result = (Q(1), Q(0))
    for item in items:
        result = pair_mul(result, item)
    return result


def normalized(m, clauses):
    assert m >= 1 and clauses
    for clause in clauses:
        assert 1 <= len(clause) <= 3
        assert all(1 <= abs(literal) <= m for literal in clause)
        assert len({abs(literal) for literal in clause}) == len(clause)


def h_value(u, clauses):
    violations = []
    for clause in clauses:
        violations.append(prod(1 - u[lit - 1] if lit > 0 else u[-lit - 1]
                               for lit in clause))
    return 2 * sum(violations) - 1


def evaluate(z, clauses):
    """Literal implementation of the signed positive-circuit recipe."""
    k = len(z)
    factors = [(z[j], Q(1)) for j in range(k)]
    factors += [(z[i], z[j]) for i in range(k) for j in range(i + 1, k)]
    f_pair = pair_product(factors)
    d_pair = pair_mul(f_pair, f_pair)
    clause_sum = (Q(0), Q(0))
    for clause in clauses:
        false_factors = [(Q(2), z[lit - 1]) if lit > 0
                         else (z[-lit - 1], Q(1)) for lit in clause]
        clause_sum = pair_add(clause_sum, pair_product(false_factors))
    h_pair = pair_add(pair_mul((Q(2), Q(0)), clause_sum), (Q(0), Q(1)))
    p_pair = pair_mul(d_pair, h_pair)
    u_value, v_value = Q(2) + p_pair[0], Q(2) + p_pair[1]
    f_direct = prod(zj - 1 for zj in z) * prod(
        z[i] - z[j] for i in range(k) for j in range(i + 1, k))
    h_direct = h_value([zj - 1 for zj in z[:-1]], clauses)
    d_direct = f_direct ** 2
    assert f_pair[0] - f_pair[1] == f_direct
    assert d_pair[0] - d_pair[1] == d_direct
    assert h_pair[0] - h_pair[1] == h_direct
    assert u_value - v_value == d_direct * h_direct
    assert all(value >= 0 for pair in (f_pair, d_pair, h_pair, p_pair)
               for value in pair)
    return u_value, v_value, d_direct, h_direct


def partitions(n):
    """All set partitions as restricted-growth strings, each exactly once."""
    def extend(labels, largest):
        if len(labels) == n:
            yield tuple(labels)
            return
        for label in range(largest + 2):
            yield from extend(labels + [label], max(largest, label))
    yield from extend([0], 0)


def bounds(m, clauses):
    q = comb(m + 2, 2)
    b = 8 * m * (len(clauses) + 1)
    m0 = 2 + 16 ** q * (128 * len(clauses) + 1)
    gamma = Q(1, 4 * b ** (2 * q) * m0 ** 2)
    return q, b, m0, gamma


def perturb(assignment, b):
    return [Q(1) + Q(i + 1, b) if bit == 0 else Q(2) - Q(i + 1, b)
            for i, bit in enumerate(assignment)] + [Q(2)]


def witness_record(assignment, clauses, negative):
    m = len(assignment)
    q, b, m0, gamma = bounds(m, clauses)
    z = perturb(assignment, b)
    assert all(1 < zj <= 2 for zj in z)
    assert len(set(z)) == len(z)
    assert all(zj - 1 >= Q(1, b) for zj in z)
    assert all(abs(z[i] - z[j]) >= Q(1, b)
               for i in range(len(z)) for j in range(i + 1, len(z)))
    u, v, d, h = evaluate(z, clauses)
    assert d >= Q(1, b ** (2 * q))
    assert 2 <= u <= m0 and 2 <= v <= m0
    if negative:
        assert h <= Q(-3, 4)
        smaller, larger = u, v
        direction = "forward U to V"
    else:
        assert h >= Q(1, 2)
        smaller, larger = v, u
        direction = "reverse V to U"
    assert larger - smaller >= Q(1, 2 * b ** (2 * q))
    # For 2 <= smaller < larger, the elementary logarithmic inequalities
    # imply 1 - log(smaller)/log(larger) >= (larger-smaller)/larger**2.
    # The right-hand side is checked with rational arithmetic only.
    rational_rate_gap = (larger - smaller) / larger ** 2
    assert rational_rate_gap >= gamma
    return {
        "assignment": list(assignment),
        "star_values": [str(value) for value in z],
        "H": str(h),
        "D": str(d),
        "spectral_U": str(u),
        "spectral_V": str(v),
        "obstructed_direction": direction,
        "rational_lower_bound_on_rate_gap": str(rational_rate_gap),
        "claimed_gamma": str(gamma),
        "gamma_bound_verified": True,
    }


def check_case(name, m, clauses, expected_sat):
    normalized(m, clauses)
    k = m + 1
    q, b, m0, gamma = bounds(m, clauses)
    boolean_points = list(product((0, 1), repeat=m))
    h_vertices = {bits: h_value(bits, clauses) for bits in boolean_points}
    satisfiers = [bits for bits, h in h_vertices.items() if h == -1]
    assert bool(satisfiers) == expected_sat
    assert all(h >= -1 and (h + 1) % 2 == 0 for h in h_vertices.values())
    if not expected_sat:
        assert min(h_vertices.values()) >= 1

    # Independent finite check of the multiaffine Boolean interpolation identity.
    grid = tuple(Q(j, 3) for j in range(4))
    grid_checks = 0
    for point in product(grid, repeat=m):
        interpolated = sum(h_vertices[bits] * prod(
            point[i] if bits[i] else 1 - point[i] for i in range(m))
            for bits in boolean_points)
        assert h_value(point, clauses) == interpolated
        if not expected_sat:
            assert interpolated >= 1
        z = [1 + value for value in point] + [Q(2)]
        u, v, _, _ = evaluate(z, clauses)
        assert 2 <= u <= m0 and 2 <= v <= m0
        grid_checks += 1

    # Every party's original ambient dimension, not just dimensions after grouping.
    dimension_points = [[Q(2)] * k]
    for j in range(k):
        point = [Q(1)] * k
        point[j] = Q(2)
        dimension_points.append(point)
    local_dimensions = []
    for point in dimension_points:
        u, v, d, _ = evaluate(point, clauses)
        assert d == 0 and u == v and u.denominator == 1
        assert 2 <= u <= m0
        local_dimensions.append(u.numerator)

    # Evaluate every proper party partition at three independent rational
    # crossing-wire assignments. Root party is index zero; leaves 1,...,k.
    proper_groupings = 0
    grouping_evaluations = 0
    ambient_products_verified = 0
    for partition in partitions(m + 2):
        if len(set(partition)) == m + 2:
            continue
        proper_groupings += 1
        for seed in range(3):
            crossing_pairs = sorted({tuple(sorted((partition[0], partition[j])))
                                     for j in range(1, k + 1)
                                     if partition[0] != partition[j]})
            crossing = {edge: Q(1) + Q(2 * index + seed + 1,
                                        2 * len(crossing_pairs) + seed + 3)
                        for index, edge in enumerate(crossing_pairs)}
            z = [Q(1) if partition[0] == partition[j] else
                 crossing[tuple(sorted((partition[0], partition[j])))]
                 for j in range(1, k + 1)]
            u, v, d, _ = evaluate(z, clauses)
            assert d == 0 and u == v
            grouping_evaluations += 1
        # Original corresponding dimensions are equal; their products remain
        # equal in every group, including unused grouped ambient coordinates.
        for group in set(partition):
            original_parties = [i for i, label in enumerate(partition) if label == group]
            grouped_dimension = prod(local_dimensions[i] for i in original_parties)
            assert grouped_dimension >= 2
            ambient_products_verified += 1

    positive_assignment = next(bits for bits in boolean_points
                               if h_vertices[bits] >= 1)
    # It falsifies at least one nonempty normalized clause, as required.
    reverse = witness_record(positive_assignment, clauses, negative=False)
    negative = witness_record(satisfiers[0], clauses, negative=True) if satisfiers else None
    return {
        "name": name,
        "variables": m,
        "clauses": clauses,
        "satisfiable": bool(satisfiers),
        "satisfying_assignments": len(satisfiers),
        "q": q,
        "B": b,
        "M0": str(m0),
        "gamma": str(gamma),
        "local_dimensions_root_then_leaves": [str(value) for value in local_dimensions],
        "local_dimension_bit_lengths": [value.bit_length() for value in local_dimensions],
        "multiaffine_grid_points_checked": grid_checks,
        "all_proper_groupings_checked": proper_groupings,
        "rational_grouping_evaluations": grouping_evaluations,
        "grouped_ambient_dimension_products_checked": ambient_products_verified,
        "forward_negative_witness": negative,
        "reverse_positive_witness": reverse,
        "all_assertions_passed": True,
    }


def main():
    # One width-m clause excluding each Boolean assignment gives normalized UNSAT.
    exclude_every_2 = [[i + 1 if bit == 0 else -(i + 1)
                       for i, bit in enumerate(bits)]
                      for bits in product((0, 1), repeat=2)]
    exclude_every_3 = [[i + 1 if bit == 0 else -(i + 1)
                       for i, bit in enumerate(bits)]
                      for bits in product((0, 1), repeat=3)]
    cases = [
        ("unit_sat", 1, [[1]], True),
        ("unit_unsat", 1, [[1], [-1]], False),
        ("two_variable_sat", 2, [[1, 2], [-1, 2], [1, -2]], True),
        ("two_variable_unsat", 2, exclude_every_2, False),
        ("three_variable_sat", 3, [[1, 2, 3], [-1, 2], [-2, 3], [1, -3]], True),
        ("three_variable_unsat", 3, exclude_every_3, False),
    ]
    results = [check_case(*case) for case in cases]
    print(json.dumps({
        "verifier": "independent standard-library Fraction implementation",
        "cases": results,
        "summary": {
            "cases_passed": len(results),
            "satisfiable_cases": sum(case["satisfiable"] for case in results),
            "unsatisfiable_cases": sum(not case["satisfiable"] for case in results),
            "local_dimensions_checked": sum(len(case["local_dimensions_root_then_leaves"]) for case in results),
            "proper_groupings_checked": sum(case["all_proper_groupings_checked"] for case in results),
            "rational_grouping_evaluations": sum(case["rational_grouping_evaluations"] for case in results),
            "cube_grid_evaluations": sum(case["multiaffine_grid_points_checked"] for case in results),
            "negative_spectral_witnesses": sum(case["forward_negative_witness"] is not None for case in results),
            "positive_spectral_witnesses": len(results),
        },
        "scope": "Finite algebraic construction and rational-gap checks only; imported spectral theorems and asymptotic complexity claims are proved or assumed separately."
    }, indent=2))


if __name__ == "__main__":
    main()
