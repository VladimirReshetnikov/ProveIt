"""Independent exact checks for RangeInverse's sparse-profile extensions.

Run from any directory with Python 3.10+:
    python3 verification/check_generalizations.py

Only the standard library is used.  This script does not import the
RangeInverse implementation or any imported fast inverse backend.  It
checks the tree, grid, polynomial-profile and crossed-transform identities
using direct matrices, independently generated selectors, and exact
Gauss--Jordan elimination over F_101.  It does not validate asymptotic
running times or numerical stability.
"""

from __future__ import annotations

from itertools import product
import json
from pathlib import Path
import random


FIELD = 101
SEED = 20261203
OUT = Path(__file__).resolve().parent


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    bt = transpose(b)
    return [[sum(x * y for x, y in zip(row, col)) % FIELD
             for col in bt] for row in a]


def apply(a, x):
    return [sum(v * w for v, w in zip(row, x)) % FIELD for row in a]


def bilinear(x, a, y):
    return sum(xi * ai for xi, ai in zip(x, apply(a, y))) % FIELD


def outer_add(a, u, v, delta):
    return [[(a[i][j] + delta * u[i] * v[j]) % FIELD
             for j in range(len(v))] for i in range(len(u))]


def support(x):
    return {i for i, value in enumerate(x) if value % FIELD}


def basis(n, i):
    return [int(j == i) for j in range(n)]


def inverse_and_determinant(a):
    """Direct exact elimination independent of the delivered adapter."""
    n = len(a)
    left = [[v % FIELD for v in row] for row in a]
    right = identity(n)
    determinant = 1
    for col in range(n):
        pivot = next((row for row in range(col, n) if left[row][col]), None)
        if pivot is None:
            return None, 0
        if pivot != col:
            left[pivot], left[col] = left[col], left[pivot]
            right[pivot], right[col] = right[col], right[pivot]
            determinant = -determinant
        value = left[col][col]
        determinant = determinant * value % FIELD
        reciprocal = pow(value, FIELD - 2, FIELD)
        left[col] = [(v * reciprocal) % FIELD for v in left[col]]
        right[col] = [(v * reciprocal) % FIELD for v in right[col]]
        for row in range(n):
            if row == col:
                continue
            multiplier = left[row][col]
            for j in range(n):
                left[row][j] = (left[row][j] - multiplier * left[col][j]) % FIELD
                right[row][j] = (right[row][j] - multiplier * right[col][j]) % FIELD
    assert left == identity(n)
    assert multiply(a, right) == identity(n)
    return right, determinant % FIELD


def random_invertible(n, rng):
    while True:
        a = [[rng.randrange(FIELD) for _ in range(n)] for _ in range(n)]
        ai, determinant = inverse_and_determinant(a)
        if ai is not None:
            return a, ai, determinant


def difference(n):
    return [[(int(i == j) - int(i == j + 1)) % FIELD
             for j in range(n)] for i in range(n)]


def kronecker(a, b):
    return [[(a[i][j] * b[k][l]) % FIELD
             for j in range(len(a[0])) for l in range(len(b[0]))]
            for i in range(len(a)) for k in range(len(b))]


def intervals(n):
    return [(lo, hi) for lo in range(n) for hi in range(lo + 1, n + 1)]


def check_transport(p, q, profiles, rng, totals, query_limit=16):
    """Test both sides independently, including unequal transforms P,Q."""
    n = len(p)
    a, ai, det_a = random_invertible(n, rng)
    b = multiply(multiply(p, a), transpose(q))
    bi, det_b = inverse_and_determinant(b)
    assert bi is not None
    _, det_p = inverse_and_determinant(p)
    _, det_q = inverse_and_determinant(q)
    assert det_b == det_a * det_p * det_q % FIELD
    assert multiply(multiply(transpose(q), bi), p) == ai
    totals["inverse_transport_matrices"] += 1
    totals["determinant_transport_checks"] += 1

    for _ in range(min(query_limit, max(1, len(profiles) ** 2))):
        x = rng.choice(profiles)
        y = rng.choice(profiles)
        expected = bilinear(x, ai, y)
        # The order Q*x, P*y is intentional.  A nonsymmetric A and
        # independently chosen P,Q exercise the crossed placement.
        actual = bilinear(apply(q, x), bi, apply(p, y))
        assert actual == expected
        totals["bilinear_transport_checks"] += 1

    for _ in range(4):
        u = rng.choice(profiles)
        v = rng.choice(profiles)
        delta = rng.randrange(1, FIELD)
        changed_a = outer_add(a, u, v, delta)
        transformed_directly = multiply(multiply(p, changed_a), transpose(q))
        transformed_incrementally = outer_add(b, apply(p, u), apply(q, v), delta)
        assert transformed_directly == transformed_incrementally
        totals["update_transport_checks"] += 1


def tree_difference(parents):
    d = identity(len(parents))
    for v in range(1, len(parents)):
        d[v][parents[v]] = FIELD - 1
    return d


def descendants(parents, ancestor):
    """Indicator generated by parent walks, independently of D_T."""
    result = []
    for vertex in range(len(parents)):
        cursor = vertex
        while cursor != ancestor and cursor != 0:
            cursor = parents[cursor]
        result.append(int(cursor == ancestor))
    return result


def check_trees(rng, totals):
    # All parent-before-child trees on up to six labelled vertices.
    trees = []
    for n in range(1, 7):
        trees.extend([(-1,) + tail
                      for tail in product(*(range(i) for i in range(1, n)))])
    # A high-degree star catches any false dimension-free point bound;
    # a long chain and a mixed larger tree exercise endpoint conventions.
    trees.extend([(-1,) + (0,) * 16,
                  tuple([-1] + list(range(11))),
                  tuple([-1] + [rng.randrange(i) for i in range(1, 13)])])
    max_point_support = 0
    for parents in trees:
        n = len(parents)
        d = tree_difference(parents)
        profiles = [descendants(parents, v) for v in range(n)]
        for v, profile in enumerate(profiles):
            assert apply(d, profile) == basis(n, v)
            totals["tree_subtree_singleton_checks"] += 1
            point_image = apply(d, basis(n, v))
            expected_vertices = {v} | {w for w in range(1, n) if parents[w] == v}
            assert support(point_image) == expected_vertices
            assert len(support(point_image)) == 1 + sum(parent == v for parent in parents[1:])
            max_point_support = max(max_point_support, len(support(point_image)))
            totals["tree_point_degree_checks"] += 1
        check_transport(d, d, profiles, rng, totals)
        # Under subtree selectors the transformed response is one entry.
        a, ai, _ = random_invertible(n, rng)
        b = multiply(multiply(d, a), transpose(d))
        bi, _ = inverse_and_determinant(b)
        assert bi is not None
        for u in range(n):
            for v in range(n):
                assert bilinear(profiles[u], ai, profiles[v]) == bi[u][v]
                totals["tree_single_entry_response_checks"] += 1
        totals["tree_cases"] += 1
    assert max_point_support == 17
    return {"all_parent_before_child_trees_through_order": 6,
            "additional_orders": [17, 12, 13],
            "maximum_observed_point_support": max_point_support}


def check_grids(rng, totals):
    shapes = [(1,), (2,), (3,), (1, 3), (2, 3), (3, 3),
              (2, 2, 2), (1, 2, 3), (2, 2, 3), (2, 2, 2, 2)]
    records = []
    for shape in shapes:
        d = [[1]]
        for side in shape:
            d = kronecker(d, difference(side))
        coordinates = list(product(*(range(side) for side in shape)))
        positions = {coordinate: i for i, coordinate in enumerate(coordinates)}
        profiles = []
        max_box_support = 0
        for box in product(*(intervals(side) for side in shape)):
            indicator = [int(all(lo <= x < hi for x, (lo, hi) in zip(coordinate, box)))
                         for coordinate in coordinates]
            actual = apply(d, indicator)
            expected = [0] * len(coordinates)
            boundaries = []
            for side, (lo, hi) in zip(shape, box):
                boundaries.append([(lo, 1)] + ([(hi, -1)] if hi < side else []))
            for corner in product(*boundaries):
                coefficient = 1
                for _, sign in corner:
                    coefficient *= sign
                expected[positions[tuple(index for index, _ in corner)]] = coefficient % FIELD
            assert actual == expected
            assert len(support(actual)) <= 2 ** len(shape)
            max_box_support = max(max_box_support, len(support(actual)))
            totals["grid_box_boundary_checks"] += 1
            profiles.append(indicator)
        max_point_support = 0
        for index, coordinate in enumerate(coordinates):
            actual_support = support(apply(d, basis(len(coordinates), index)))
            expected_support = {
                positions[tuple(x + bit for x, bit in zip(coordinate, bits))]
                for bits in product((0, 1), repeat=len(shape))
                if all(x + bit < side for x, bit, side in zip(coordinate, bits, shape))
            }
            assert actual_support == expected_support
            assert len(actual_support) <= 2 ** len(shape)
            max_point_support = max(max_point_support, len(actual_support))
            totals["grid_point_support_checks"] += 1
        check_transport(d, d, profiles, rng, totals, query_limit=32)
        records.append({"shape": list(shape), "order": len(coordinates),
                        "boxes": len(profiles),
                        "maximum_box_support": max_box_support,
                        "maximum_point_support": max_point_support,
                        "support_bound": 2 ** len(shape)})
        totals["grid_cases"] += 1
    return records


def evaluate_polynomial(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + coefficient) % FIELD
    return value


def backward_difference(values):
    return [(value - (values[i - 1] if i else 0)) % FIELD
            for i, value in enumerate(values)]


def check_polynomials(rng, totals):
    orders = [1, 2, 3, 5, 8, 13]
    derivative_orders = [1, 2, 3, 4, 5]
    maximum_support = {}
    for n in orders:
        d = difference(n)
        dr = identity(n)
        for r in derivative_orders:
            dr = multiply(dr, d)
            coefficients = [[int(j == degree) for j in range(r)]
                            for degree in range(r)]
            coefficients += [[rng.randrange(FIELD) for _ in range(r)] for _ in range(3)]
            saved_profiles = []
            local_maximum = 0
            for lo, hi in intervals(n):
                boundary_band = (set(range(lo, min(n, lo + r)))
                                 | set(range(hi, min(n, hi + r))))
                for coeff in coefficients:
                    # Directly evaluate the original piece; no difference
                    # formula is used when building its values.
                    profile = [evaluate_polynomial(coeff, i + 1) if lo <= i < hi else 0
                               for i in range(n)]
                    actual = apply(dr, profile)
                    repeated = profile
                    for _ in range(r):
                        repeated = backward_difference(repeated)
                    assert actual == repeated
                    assert support(actual) <= boundary_band
                    assert len(support(actual)) <= 2 * r
                    local_maximum = max(local_maximum, len(support(actual)))
                    totals["polynomial_interval_support_checks"] += 1
                    if len(saved_profiles) < 24 or rng.randrange(50) == 0:
                        saved_profiles.append(profile)
            for i in range(n):
                actual_support = support(apply(dr, basis(n, i)))
                assert actual_support <= set(range(i, min(n, i + r + 1)))
                assert len(actual_support) <= r + 1
                totals["polynomial_point_support_checks"] += 1
            for _ in range(8):
                # Sum three independently generated interval pieces, allowing
                # overlap, so the union bound cannot rely on disjoint pieces.
                pieces = []
                for _ in range(3):
                    lo, hi = rng.choice(intervals(n))
                    coeff = [rng.randrange(FIELD) for _ in range(r)]
                    pieces.append([evaluate_polynomial(coeff, i + 1)
                                   if lo <= i < hi else 0 for i in range(n)])
                combined = [sum(piece[i] for piece in pieces) % FIELD for i in range(n)]
                actual = apply(dr, combined)
                expected = [sum(apply(dr, piece)[i] for piece in pieces) % FIELD
                            for i in range(n)]
                assert actual == expected
                assert len(support(actual)) <= 2 * r * len(pieces)
                totals["piecewise_polynomial_support_checks"] += 1
                saved_profiles.append(combined)
            check_transport(dr, dr, saved_profiles, rng, totals)
            maximum_support[f"n={n},r={r}"] = local_maximum
            totals["polynomial_transform_cases"] += 1
    return {"matrix_orders": orders, "difference_orders": derivative_orders,
            "maximum_observed_interval_support": maximum_support,
            "coefficient_families_per_interval": "all monomials of degree < r and three seeded polynomials",
            "pieces_per_piecewise_test": 3}


def check_crossed_transforms(rng, totals):
    for n in range(2, 9):
        # P and Q deliberately differ.  The diagonal also makes det(P)
        # nonunit, testing the denominator in the general determinant rule.
        p = difference(n)
        for i in range(n):
            p[i] = [((i + 2) * value) % FIELD for value in p[i]]
        q = tree_difference((-1,) + (0,) * (n - 1))
        profiles = [basis(n, i) for i in range(n)]
        profiles += [[rng.randrange(FIELD) for _ in range(n)] for _ in range(5)]
        check_transport(p, q, profiles, rng, totals, query_limit=32)
        totals["unequal_transform_cases"] += 1


def main():
    rng = random.Random(SEED)
    totals = {key: 0 for key in [
        "tree_cases", "tree_subtree_singleton_checks", "tree_point_degree_checks",
        "tree_single_entry_response_checks", "grid_cases", "grid_box_boundary_checks",
        "grid_point_support_checks", "polynomial_transform_cases",
        "polynomial_interval_support_checks", "polynomial_point_support_checks",
        "piecewise_polynomial_support_checks", "unequal_transform_cases",
        "inverse_transport_matrices", "determinant_transport_checks",
        "bilinear_transport_checks", "update_transport_checks",
    ]}
    tree_scope = check_trees(rng, totals)
    grid_scope = check_grids(rng, totals)
    polynomial_scope = check_polynomials(rng, totals)
    check_crossed_transforms(rng, totals)
    result = {
        "status": "PASS", "field": FIELD, "seed": SEED,
        "validation_scope": "Exact sparse supports and inverse/update/readout transport for trees, grids, polynomial profiles, and unequal transforms.",
        "not_validated": "Imported fast asymptotic inverse kernels, full implementations of the generalized data structures, numerical stability, and proof formalization.",
        "totals": totals, "tree_scope": tree_scope,
        "grid_scope": grid_scope, "polynomial_scope": polynomial_scope,
    }
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "generalizations.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    lines = ["RangeInverse sparse-profile generalization checks: PASS",
             f"Exact field: F_{FIELD}; deterministic seed: {SEED}",
             "No RangeInverse or imported fast-backend code was called.", ""]
    lines.extend(f"{key}: {value}" for key, value in totals.items())
    lines.extend(["", "Tree point support attains 17 on the 17-vertex star; the bound is degree-sensitive.",
                  "Grid box and point supports attain 16 on the 2x2x2x2 grid; dependence on dimension is explicit.",
                  "Polynomial interval supports satisfy <=2r, including intervals touching either array boundary.",
                  "Unequal P,Q checks use the crossed readout (Q*x)^T B^-1 (P*y).",
                  "These checks validate algebra and support claims, not fast asymptotic implementations."])
    transcript = "\n".join(lines) + "\n"
    (OUT / "generalizations.txt").write_text(transcript, encoding="utf-8")
    print(transcript, end="")


if __name__ == "__main__":
    main()
