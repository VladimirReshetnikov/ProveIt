"""Finite exact-arithmetic audits of geometry_hash.py.

These checks are examples and regression tests, not a substitute for the
manuscript's proofs or a benchmark of its asymptotic algorithms.
Run: python code/test_geometry.py
"""

import hashlib
import json
import platform
import random
import time
from itertools import combinations, product
from pathlib import Path

import sympy as sp

from geometry_hash import (
    _integer_interval, avoid_hyperplanes, build_ellipsoid, build_local_hash,
    enumerate_ellipsoid, first_prime_after, hash_vector, normalize_columns,
)


def maximal_minor(A):
    r, n = A.shape
    return max(abs(int(A.extract(range(r), I).det())) for I in combinations(range(n), r))


def brute_ellipsoid(Q, center, radius_squared):
    """Independent Cartesian enumeration, used only for tiny unskewed cases."""
    Q, center = sp.Matrix(Q), sp.Matrix(center)
    inverse = Q.inv()
    bounds = [_integer_interval(center[i], radius_squared * inverse[i, i])
              for i in range(Q.rows)]
    found = []
    for point in product(*(range(a, b + 1) for a, b in bounds)):
        difference = sp.Matrix(point) - center
        if (difference.T * Q * difference)[0] <= radius_squared:
            found.append(tuple(point))
    return sorted(found)


def test_normalization():
    A = sp.Matrix([[2, 0, 2], [0, 3, 3]])
    out = normalize_columns(A, [4, 9])
    assert out["A"] == sp.Matrix([[1, 0, 1], [0, 1, 1]])
    assert out["b"] == sp.Matrix([2, 3])
    assert out["consistent"] and out["lattice_feasible"]
    assert maximal_minor(out["A"]) == 1

    embedded = normalize_columns([[2, 2], [3, 3]], [4, 6])
    assert embedded["rank"] == 1 and embedded["A"] == sp.Matrix([[1, 1]])
    assert embedded["b"] == sp.Matrix([2])
    assert maximal_minor(embedded["A"]) == 1
    assert not normalize_columns([[2, 2], [3, 3]], [4, 7])["consistent"]
    outside = normalize_columns([[2, 2], [4, 4]], [1, 2])
    assert outside["consistent"] and not outside["lattice_feasible"]
    assert outside["b"] == sp.Matrix([sp.Rational(1, 2)])
    zero = normalize_columns([[0, 0]], [0])
    assert zero["rank"] == 0 and zero["lattice_feasible"]
    assert not normalize_columns([[0, 0]], [1])["consistent"]
    return {"status": "passed", "cases": 7,
            "intrinsic_delta_after_unequal_row_scaling": 1,
            "dependent_row_inconsistency_detected": True,
            "nonintegral_lattice_rhs_detected": True}


def test_covariance_updates_and_enumeration():
    rng = random.Random(20261201)
    cases = [sp.Matrix([[1, 0, 11], [0, 1, 7]])]
    for _ in range(8):
        cases.append(sp.Matrix([[1, 0, rng.randrange(-3, 4), rng.randrange(-3, 4)],
                                [0, 1, rng.randrange(-3, 4), rng.randrange(-3, 4)]]))
    records = []
    for index, A in enumerate(cases):
        result = build_ellipsoid(A)
        Q, r = result["Q"], A.rows
        delta = maximal_minor(A)
        assert all((A[:, j].T * Q * A[:, j])[0] <= 1 for j in range(A.cols))
        assert Q.det() >= sp.Rational(sp.factorial(r), 4**r * r**r * delta**2)
        assert all(ratio > sp.Rational(3, 2) for ratio in result["determinant_ratios"])
        center = sp.Matrix([sp.Rational(1, 3), sp.Rational(-2, 5)])
        radius_squared = sp.Rational(1, 3)
        actual = enumerate_ellipsoid(A, Q, center, radius_squared, True)
        expected = brute_ellipsoid(Q, center, radius_squared)
        assert actual["points"] == expected
        records.append({"case": index, "delta": delta, "updates": result["updates"],
                        "points": len(expected), "nodes": actual["nodes_total"]})
    assert records[0]["updates"] > 0

    # First pivot columns generate a proper sublattice; later columns make
    # the full column lattice Z^2.  This exercises all six HNF cosets.
    A = sp.Matrix([[2, 0, 1, 0], [0, 3, 0, 1]])
    Q = build_ellipsoid(A)["Q"]
    center = sp.Matrix([sp.Rational(1, 3), sp.Rational(-2, 5)])
    stats = enumerate_ellipsoid(A, Q, center, sp.Rational(1, 2), True)
    assert stats["cosets"] == 6
    assert stats["points"] == brute_ellipsoid(Q, center, sp.Rational(1, 2))
    assert len(stats["points"]) == len(set(stats["points"]))

    assert enumerate_ellipsoid(sp.Matrix([[1]]), sp.eye(1), [sp.Rational(1, 2)],
                               sp.Rational(1, 4)) == [(0,), (1,)]
    assert enumerate_ellipsoid(sp.eye(2), sp.eye(2), [sp.Rational(1, 3), 0], 0) == []
    assert enumerate_ellipsoid(sp.eye(2), sp.eye(2), [3, -2], 0) == [(3, -2)]
    return {"status": "passed", "randomized_case_seed": 20261201,
            "exact_cases": records, "proper_sublattice_cosets": 6,
            "proper_sublattice_points": len(stats["points"]),
            "boundary_cases": 3}


def test_skew_invariance():
    shear = 10**6 + 3
    U = sp.Matrix([[1, shear], [0, 1]])
    A = sp.Matrix([[1, 0, 1], [0, 1, 1]])
    transformed = U * A
    assert normalize_columns(transformed)["A"] == transformed
    Q = build_ellipsoid(A)["Q"]
    Q_skew = build_ellipsoid(transformed)["Q"]
    assert U.T * Q_skew * U == Q
    center = sp.Matrix([sp.Rational(2, 5), sp.Rational(-1, 3)])
    base = enumerate_ellipsoid(A, Q, center, sp.Rational(5, 2), True)
    skew = enumerate_ellipsoid(transformed, Q_skew, U * center, sp.Rational(5, 2), True)
    image = sorted(tuple(int(x) for x in U * sp.Matrix(z)) for z in base["points"])
    assert skew["points"] == image
    assert skew["nodes_by_depth"] == base["nodes_by_depth"]
    return {"status": "passed", "unimodular_shear": shear,
            "states": len(image), "base_nodes": base["nodes_by_depth"],
            "sheared_nodes": skew["nodes_by_depth"],
            "largest_output_coordinate": max(abs(x) for z in image for x in z)}


def test_triangular_avoidance():
    D = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (1, -1, 0), (0, 1, 1), (2, 3, 1)]
    v = avoid_hyperplanes(D, 7)
    assert v == (1, 2, 0)
    assert all(hash_vector(d, 7, v) for d in D)
    try:
        avoid_hyperplanes([(7, 0)], 7)
    except ValueError:
        rejection = True
    else:
        rejection = False
    assert rejection
    assert [first_prime_after(b) for b in (2, 3, 10, 100)] == [3, 5, 11, 101]
    return {"status": "passed", "constraints": len(D), "prime": 7,
            "chosen_vector": list(v), "zero_mod_prime_rejected": True,
            "exact_sieve_cases": 4}


def audit_translated_transition(A, Q, hash_data, center):
    p, v = hash_data["p"], hash_data["v"]
    r = A.rows
    child = enumerate_ellipsoid(A, Q, center, 4 * r)
    parent = enumerate_ellipsoid(A, Q, 2 * sp.Matrix(center), 4 * r)
    index = {hash_vector(x, p, v): x for x in child}
    assert len(index) == len(child)
    costs = {x: 7 * x[0] - 3 * x[1] + (x[0]**2 + 2*x[1]**2) % 5 - 20 for x in child}
    exact_cost, modular_cost, sum_decode = {}, {}, {}
    weight = p + 1
    for x in child:
        for y in child:
            z = tuple(a + b for a, b in zip(x, y))
            h = (hash_vector(x, p, v) + hash_vector(y, p, v)) % p
            assert h == hash_vector(z, p, v)
            assert h not in sum_decode or sum_decode[h] == z
            sum_decode[h] = z
            cost = costs[x] + costs[y]
            exact_cost[z] = min(exact_cost.get(z, cost), cost)
            encoded = weight * cost + hash_vector(x, p, v)
            modular_cost[h] = min(modular_cost.get(h, encoded), encoded)
    finite, negative = 0, 0
    for z in parent:
        h = hash_vector(z, p, v)
        if h not in modular_cost:
            assert z not in exact_cost
            continue
        assert sum_decode[h] == z
        cost, left_hash = divmod(modular_cost[h], weight)
        assert cost == exact_cost[z]
        x, y = index[left_hash], index[(h - left_hash) % p]
        assert tuple(a + b for a, b in zip(x, y)) == z
        assert costs[x] + costs[y] == cost
        finite += 1
        negative += int(cost < 0)
    return {"center": [str(x) for x in center], "child_states": len(child),
            "parent_states": len(parent), "distinct_pair_sums": len(sum_decode),
            "finite_parent_transitions": finite, "negative_cost_witnesses": negative,
            "ordered_pairs_checked": len(child)**2}


def test_local_hash_and_transitions():
    A = sp.Matrix([[1, 0, 1], [0, 1, 1]])
    Q = build_ellipsoid(A)["Q"]
    data = build_local_hash(A, Q)
    D = set(data["D"])
    assert (0, 0) not in D
    assert all(tuple(-x for x in d) in D for d in D)
    assert all(hash_vector(d, data["p"], data["v"]) != 0 for d in D)
    assert data["p"] > len(D)
    assert data["p"]**2 * Q.det() > 64 * A.rows
    assert all(any(x % data["p"] for x in d) for d in D)
    centers = [sp.Matrix([0, 0]),
               sp.Matrix([sp.Rational(1, 3), sp.Rational(-2, 5)]),
               sp.Matrix([10**6 + sp.Rational(1, 3), -2*10**6 + sp.Rational(2, 5)])]
    transitions = [audit_translated_transition(A, Q, data, c) for c in centers]
    assert transitions[0]["negative_cost_witnesses"] > 0

    U = sp.Matrix([[1, 100003], [0, 1]])
    skew_A = U * A
    skew_Q = build_ellipsoid(skew_A)["Q"]
    skew_hash = build_local_hash(skew_A, skew_Q)
    expected_D = {tuple(int(x) for x in U * sp.Matrix(d)) for d in D}
    assert set(skew_hash["D"]) == expected_D
    assert skew_hash["p"] == data["p"]
    assert all(hash_vector(d, skew_hash["p"], skew_hash["v"]) for d in expected_D)
    return {"status": "passed", "difference_vectors": len(D),
            "prime": data["p"], "hash_vector": list(data["v"]),
            "enumeration_nodes": data["enumeration_nodes"],
            "antipodal_pairs": len(D)//2, "translated_transitions": transitions,
            "skew_hash_vector": list(skew_hash["v"]),
            "skew_prime_unchanged": True}


def main():
    start = time.monotonic()
    tests = {}
    for name, function in [
        ("normalization", test_normalization),
        ("covariance_and_exact_enumeration", test_covariance_updates_and_enumeration),
        ("skew_invariance", test_skew_invariance),
        ("triangular_hyperplane_avoidance", test_triangular_avoidance),
        ("local_hash_and_exact_transitions", test_local_hash_and_transitions),
    ]:
        before = time.monotonic()
        tests[name] = function()
        tests[name]["elapsed_seconds"] = round(time.monotonic() - before, 3)
        print(name + ": passed", flush=True)
    directory = Path(__file__).resolve().parents[1] / "validation"
    directory.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_name("geometry_hash.py")
    report = {
        "status": "passed", "scope": "finite exact-arithmetic validation; not a formal proof",
        "python_version": platform.python_version(), "sympy_version": sp.__version__,
        "geometry_code_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "tests": tests, "total_elapsed_seconds": round(time.monotonic() - start, 3),
    }
    path = directory / "geometry_results.json"
    path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(str(path), flush=True)


if __name__ == "__main__":
    main()
