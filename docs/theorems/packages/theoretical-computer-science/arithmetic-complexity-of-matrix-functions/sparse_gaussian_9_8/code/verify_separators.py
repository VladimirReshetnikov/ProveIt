#!/usr/bin/env python3
"""Check every separator boundary, exact recursive determinants, and roots.

Usage: python3 verify_separators.py [--output ../verification/separators.json]
"""

import argparse
import json
import random
from pathlib import Path

from networks import (approximate_covariances, build_network, crossbar_vertices, nested_schur,
                      precision_matrix)


def verify_structure(m):
    network = build_network(m, "triangle")
    n = network["n"]
    assert n == 12 * m * m - 3 * m
    assert len(network["edges"]) == 15 * m * m - 6 * m
    adjacency = [set() for _ in range(n)]
    for u, v, _, _, _ in network["edges"]:
        assert u != v and v not in adjacency[u]
        adjacency[u].add(v)
        adjacency[v].add(u)
    assert max(map(len, adjacency)) <= 3
    assert all(len(c) == 4 * m - 1 for c in network["clusters"].values())
    assert sorted(v for c in network["clusters"].values() for v in c) == list(range(n))
    visited = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adjacency[u] - visited:
            visited.add(v)
            stack.append(v)
    assert len(visited) == n
    counter = 0
    levels = {}

    def check(bar, depth):
        nonlocal counter
        counter += 1
        r = bar["scale"]
        levels[depth] = levels.get(depth, 0) + 1
        interior = set(crossbar_vertices(bar))
        separator = set(bar["separator"])
        boundary = {v for u in interior for v in adjacency[u] if v not in interior}
        assert len(interior) == len(crossbar_vertices(bar)) == 4 * r * r - 2 * r
        assert len(separator) == 2 * r
        assert boundary == set(bar["boundary"])
        assert len(boundary) == 2 * r
        expected = set(separator)
        child_sets = []
        for child in bar["children"]:
            child_nodes = set(crossbar_vertices(child))
            assert not (expected & child_nodes)
            expected |= child_nodes
            assert set(child["boundary"]) <= separator
            assert len(child["boundary"]) == r
            child_sets.append(child_nodes)
            check(child, depth + 1)
        assert expected == interior
        if r == 1:
            assert not bar["children"]
        else:
            assert len(bar["children"]) == 4
            for i, child_set in enumerate(child_sets):
                outside_siblings = set().union(*(child_sets[j] for j in range(4) if j != i))
                assert all(not (adjacency[u] & outside_siblings) for u in child_set)
    top = set(network["top_separator"])
    partition = set(top)
    for bar in network["crossbars"]:
        assert set(bar["boundary"]) <= top
        interior = set(crossbar_vertices(bar))
        assert not (partition & interior)
        partition |= interior
        check(bar, 0)
    assert partition == set(range(n))
    assert counter == 4 * m * m - 1
    return {"m": m, "vertices": n, "edges": len(network["edges"]),
            "max_degree": max(map(len, adjacency)), "crossbars_checked": counter,
            "crossbars_per_depth": levels, "status": "passed"}


def verify_path(m):
    network = build_network(m, "path")
    assert network["n"] == 8 * m * m - 3 * m
    assert len(network["edges"]) == 10 * m * m - 6 * m
    degrees = [0] * network["n"]
    for u, v, _, _, _ in network["edges"]:
        degrees[u] += 1
        degrees[v] += 1
    assert max(degrees) <= 3
    return {"m": m, "vertices": network["n"], "edges": len(network["edges"]),
            "max_degree": max(degrees), "status": "passed"}


def verify_exact(m):
    import sympy as sp
    network = build_network(m)
    rng = random.Random(81037 + m)
    weights = [sp.Rational(4 + rng.randrange(4), 4) for _ in network["edges"]]
    masses = [sp.Rational(5 + rng.randrange(4), 5) for _ in range(network["n"])]
    eta = sp.Rational(3, 7)
    result = nested_schur(network, weights, masses, eta)
    dense = precision_matrix(network, weights, masses, eta)
    determinant = dense.det(method="domain-ge")
    assert result["determinant"] == determinant
    top = result["terminal_order"]
    dense_inverse = dense.inv(method="DM")
    selected_inverse = dense_inverse.extract(top, top)
    assert result["schur"].inv(method="DM") == selected_inverse
    assert sum(result["elimination_dimensions"]) == network["n"]
    numerator, denominator = determinant.as_numer_denom()
    return {"m": m, "vertices": network["n"], "eta": str(eta),
            "determinant_numerator_bits": int(numerator).bit_length(),
            "determinant_denominator_bits": int(denominator).bit_length(),
            "max_eliminated_block": result["max_eliminated_block"],
            "max_front_size": result["max_front_size"],
            "eliminated_block_count": len(result["elimination_dimensions"]),
            "determinant_matches_dense": True, "root_covariance_matches_dense": True,
            "status": "passed"}


def verify_approximation():
    import sympy as sp
    network = build_network(2)
    pairs = [(network["roots"]["A", i], network["roots"]["C", j])
             for i in range(2) for j in range(2)]
    weights = [sp.Rational(3, 2)] * len(network["edges"])
    eta = sp.Rational(1, 2)
    exact = precision_matrix(network, weights, eta=eta).inv(method="DM")
    answer = approximate_covariances(network, pairs, weights, eta=float(eta),
                                    epsilon=0.2, delta=0.01, seed=120126)
    truth = [float(exact[i, j]) for i, j in pairs]
    error = max(abs(a - b) for a, b in zip(answer["estimates"], truth))
    assert error <= 0.2
    return {"m": 2, "pairs": pairs, "epsilon": 0.2, "delta": 0.01,
            "seed": 120126, "exact_values": truth, "max_absolute_error": error,
            **answer, "status": "passed",
            "note": "Seeded floating-point illustration; not a proof of concentration or rounding stability."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", default=str(Path(__file__).resolve().parents[1] / "verification" / "separators.json"))
    args = parser.parse_args()
    result = {"structure": [verify_structure(m) for m in (1, 2, 4, 8, 16, 32)],
              "path_structure": [verify_path(m) for m in (1, 2, 4, 8, 16, 32)],
              "exact_reference": [verify_exact(m) for m in (1, 2)],
              "approximation_demo": verify_approximation(),
              "note": "Finite checks support the construction; the asymptotic proof is in the paper."}
    output = Path(args.output)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": "passed", "triangle_sizes": len(result["structure"]),
                      "path_sizes": len(result["path_structure"]),
                      "exact_instances": len(result["exact_reference"]),
                      "output": str(output)}, indent=2))


if __name__ == "__main__":
    main()
