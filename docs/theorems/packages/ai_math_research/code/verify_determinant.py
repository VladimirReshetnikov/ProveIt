#!/usr/bin/env python3
"""Exact finite checks for the normalized-determinant research note.

Uses only Python's standard library. These checks verify finite algebraic
examples, normalization, and the exchange condition used in the proof.
They do not verify the imported Euclidean Steinitz theorem or its constant.
"""

from argparse import ArgumentParser
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def matvec(a, x):
    return tuple(dot(row, x) for row in a)


def matmul(a, b):
    return tuple(tuple(dot(row, col) for col in zip(*b)) for row in a)


def minors_2_by_3(a):
    return (
        a[0][1] * a[1][2] - a[0][2] * a[1][1],
        a[0][2] * a[1][0] - a[0][0] * a[1][2],
        a[0][0] * a[1][1] - a[0][1] * a[1][0],
    )


def primitive_and_normalized_delta(a):
    cof = minors_2_by_3(a)
    divisor = reduce(gcd, cof, 0)
    if divisor == 0:
        return None
    g = tuple(x // divisor for x in cof)
    if next(x for x in g if x) < 0:
        g = tuple(-x for x in g)
    delta = max(map(abs, cof)) // divisor
    return g, delta, divisor, max(map(abs, cof))


def exhaustive_codimension_one():
    transforms = (
        ((1, 1), (0, 1)),
        ((2, 1), (1, 1)),
        ((2, 0), (0, 3)),  # Non-unimodular, determinant six.
        ((0, 1), (-1, 0)),
    )
    rank_two = rank_below_two = normalization_checks = 0
    largest_norm = -1
    largest_ratio = Fraction(-1)
    norm_witness = ratio_witness = None
    for entries in product(range(-2, 3), repeat=6):
        a = (entries[:3], entries[3:])
        value = primitive_and_normalized_delta(a)
        if value is None:
            rank_below_two += 1
            continue
        rank_two += 1
        g, delta, divisor, maxminor = value
        assert matvec(a, g) == (0, 0)
        assert reduce(gcd, g, 0) == 1
        # A rank-two matrix with three columns has a one-dimensional
        # rational kernel. Its primitive generator and its negative are
        # exactly its Graver basis.
        assert max(map(abs, g)) == delta
        norm = sum(map(abs, g))
        assert norm <= 3 * delta
        ratio = Fraction(norm, delta)
        witness = {
            "matrix": a,
            "primitive_kernel": g,
            "l1_norm": norm,
            "maximal_minor": maxminor,
            "gcd_of_maximal_minors": divisor,
            "normalized_maximal_minor": delta,
        }
        if norm > largest_norm:
            largest_norm, norm_witness = norm, witness
        if ratio > largest_ratio:
            largest_ratio, ratio_witness = ratio, witness
        for transform in transforms:
            transformed = primitive_and_normalized_delta(matmul(transform, a))
            assert transformed is not None
            assert transformed[0] == g
            assert transformed[1] == delta
            det = abs(transform[0][0] * transform[1][1]
                      - transform[0][1] * transform[1][0])
            assert transformed[2] == det * divisor
            assert transformed[3] == det * maxminor
            normalization_checks += 1
    return {
        "entry_set": [-2, -1, 0, 1, 2],
        "shape": [2, 3],
        "matrices_enumerated": rank_two + rank_below_two,
        "rank_two_matrices": rank_two,
        "lower_rank_matrices_skipped": rank_below_two,
        "row_transforms": transforms,
        "normalization_checks": normalization_checks,
        "largest_l1_norm": largest_norm,
        "largest_l1_norm_witness": norm_witness,
        "largest_ratio_l1_to_normalized_delta": str(largest_ratio),
        "largest_ratio_witness": ratio_witness,
    }


def determinant(a):
    """Fraction-free Bareiss determinant, including zero pivots."""
    n = len(a)
    if n == 0:
        return 1
    m = [list(row) for row in a]
    previous = 1
    sign = 1
    for k in range(n - 1):
        if m[k][k] == 0:
            pivot = next((i for i in range(k + 1, n) if m[i][k]), None)
            if pivot is None:
                return 0
            m[k], m[pivot] = m[pivot], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = m[i][j] * m[k][k] - m[i][k] * m[k][j]
                assert numerator % previous == 0
                m[i][j] = numerator // previous
            m[i][k] = 0
        previous = m[k][k]
    return sign * m[-1][-1]


def lower_bound_family():
    cases = []
    for rank in range(1, 9):
        for scale in [1, 2, 3, 5, 10, 100, 10000]:
            a = [[0] * (rank + 1) for _ in range(rank)]
            for row in range(rank - 1):
                a[row][row], a[row][row + 1] = 1, -1
            a[rank - 1][rank - 1], a[rank - 1][rank] = scale - 1, -scale
            minors = [determinant([[row[j] for j in cols] for row in a])
                      for cols in combinations(range(rank + 1), rank)]
            divisor = reduce(gcd, minors, 0)
            delta = max(map(abs, minors)) // divisor
            g = (scale,) * rank + (scale - 1,)
            assert matvec(a, g) == (0,) * rank
            assert reduce(gcd, g, 0) == 1
            assert sorted(map(abs, minors)) == sorted([scale] * rank + [scale - 1])
            assert divisor == 1 and delta == scale
            assert sum(map(abs, g)) == (rank + 1) * scale - 1
            cases.append({"rank": rank, "D": scale, "normalized_delta": delta,
                          "primitive_l1": sum(map(abs, g))})
    return {"description": "Rows e_i-e_(i+1) for i<r; last row (D-1)e_r-D e_(r+1)",
            "cases_checked": len(cases), "cases": cases}


def solve_square(a, b):
    n = len(a)
    m = [[Fraction(x) for x in row] + [Fraction(rhs)] for row, rhs in zip(a, b)]
    for k in range(n):
        pivot = next((i for i in range(k, n) if m[i][k]), None)
        if pivot is None:
            return None
        m[k], m[pivot] = m[pivot], m[k]
        value = m[k][k]
        m[k] = [x / value for x in m[k]]
        for i in range(n):
            if i != k:
                value = m[i][k]
                m[i] = [x - value * y for x, y in zip(m[i], m[k])]
    return tuple(row[-1] for row in m)


def lp_vertices(a, b, lower, upper):
    rank, n = len(a), len(lower)
    vertices = set()
    for free in combinations(range(n), rank):
        fixed = tuple(i for i in range(n) if i not in free)
        for choices in product((0, 1), repeat=len(fixed)):
            x = [Fraction(0)] * n
            for i, side in zip(fixed, choices):
                x[i] = Fraction((lower, upper)[side][i])
            rhs = [bb - sum(row[i] * x[i] for i in fixed) for row, bb in zip(a, b)]
            values = solve_square([[row[i] for i in free] for row in a], rhs)
            if values is None:
                continue
            for i, value in zip(free, values):
                x[i] = value
            if all(lo <= xx <= hi for lo, xx, hi in zip(lower, x, upper)):
                assert matvec(a, x) == tuple(map(Fraction, b))
                vertices.add(tuple(x))
    return vertices


def trunc_towards_zero(x):
    return int(x)  # Fraction.__int__ truncates towards zero exactly.


def box_proximity_fixtures():
    fixtures = [
        {"name": "one_fractional_coordinate", "A": [[2, 3, 5]], "b": [7],
         "c": [1, 1, 1], "lower": [0, 0, 0], "upper": [3, 3, 3]},
        {"name": "two_fractional_coordinates", "A": [[1, 1, 1, 0], [0, 2, 1, 1]],
         "b": [3, 3], "c": [1, 1, 4, 4], "lower": [0, 0, 0, 0], "upper": [3, 3, 3, 3]},
        {"name": "signed_matrix_and_box", "A": [[2, -3, 1]], "b": [1],
         "c": [2, 1, 3], "lower": [-2, -2, -2], "upper": [2, 2, 2]},
        {"name": "optimal_face_tie", "A": [[2, 3]], "b": [6],
         "c": [0, 0], "lower": [0, 0], "upper": [3, 2]},
    ]
    records = []
    all_exchange_candidates = 0
    for f in fixtures:
        a, b, c, lo, hi = (f[k] for k in ("A", "b", "c", "lower", "upper"))
        vertices = lp_vertices(a, b, lo, hi)
        assert vertices
        lp_objective = min(dot(c, x) for x in vertices)
        x = min(x for x in vertices if dot(c, x) == lp_objective)
        integer_points = [z for z in product(*(range(l, u + 1) for l, u in zip(lo, hi)))
                          if matvec(a, z) == tuple(b)]
        assert integer_points
        ip_objective = min(dot(c, z) for z in integer_points)
        optimal_integer = [z for z in integer_points if dot(c, z) == ip_objective]
        z = min(optimal_integer, key=lambda y: (sum(abs(yy - xx) for yy, xx in zip(y, x)), y))
        difference = tuple(Fraction(zz) - xx for zz, xx in zip(z, x))
        q = tuple(map(trunc_towards_zero, difference))
        beta = tuple(dd - qq for dd, qq in zip(difference, q))
        fractional_count = sum(xx.denominator != 1 for xx in x)
        assert fractional_count <= len(a)
        assert sum(bb != 0 for bb in beta) == fractional_count
        assert all(abs(bb) < 1 for bb in beta)
        assert matvec(a, tuple(Fraction(qq) + bb for qq, bb in zip(q, beta))) == (0,) * len(a)
        candidates = 0
        for h in product(*(range(0, qq + 1) if qq >= 0 else range(qq, 1) for qq in q)):
            if not any(h):
                continue
            candidates += 1
            if matvec(a, h) == (0,) * len(a):
                # This would contradict minimum-distance optimality. The
                # assertions document the exchange rather than suppress it.
                x_plus = tuple(xx + hh for xx, hh in zip(x, h))
                z_minus = tuple(zz - hh for zz, hh in zip(z, h))
                assert all(l <= xx <= u for l, xx, u in zip(lo, x_plus, hi))
                assert all(l <= zz <= u for l, zz, u in zip(lo, z_minus, hi))
                assert dot(c, h) == 0
                raise AssertionError("Closest optimal integer point admitted a conformal kernel exchange")
        all_exchange_candidates += candidates
        records.append({**f, "lp_vertex": list(map(str, x)), "lp_objective": str(lp_objective),
                        "closest_optimal_integer_point": z, "ip_objective": ip_objective,
                        "l1_distance": str(sum(map(abs, difference))),
                        "fractional_coordinates": fractional_count,
                        "integer_part": q, "fractional_remainder": list(map(str, beta)),
                        "nonzero_conformal_candidates_checked": candidates,
                        "lp_vertices_enumerated": len(vertices),
                        "feasible_integer_points_enumerated": len(integer_points)})
    return {"fixtures_checked": len(records), "conformal_candidates_checked": all_exchange_candidates,
            "fixtures": records}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] / "determinant_checks.json")
    args = parser.parse_args()
    result = {
        "check_version": 1,
        "arithmetic": "exact integers and fractions; Python standard library only",
        "scope": "Finite algebra and proof-mechanism checks, not a verification of the universal theorem or imported Steinitz constant.",
        "exhaustive_2_by_3": exhaustive_codimension_one(),
        "linear_lower_bound_family": lower_bound_family(),
        "box_proximity": box_proximity_fixtures(),
        "status": "all checks passed",
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": result["status"], "output": str(args.output),
                      "rank_two_matrices": result["exhaustive_2_by_3"]["rank_two_matrices"],
                      "normalization_checks": result["exhaustive_2_by_3"]["normalization_checks"],
                      "lower_bound_fixtures": result["linear_lower_bound_family"]["cases_checked"],
                      "proximity_fixtures": result["box_proximity"]["fixtures_checked"]}))


if __name__ == "__main__":
    main()
