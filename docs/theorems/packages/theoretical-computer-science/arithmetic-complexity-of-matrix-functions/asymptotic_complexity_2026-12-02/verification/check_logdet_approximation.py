#!/usr/bin/env python3
"""Reference checks for a local closed-walk logdet approximation.

This program checks finite examples. The analytic tail formula comes from
the convergent logarithm series; floating-point tests are not its proof.
Trace powers are enumerated with a depth-first stack of at most k+1 frames,
without storing a dense matrix power. Dense NumPy powers are used only as
an independent small-case reference. A rational matrix-forest check uses
SymPy and exhaustive edge subsets.

Run: python3 verification/check_logdet_approximation.py
Dependencies: numpy, sympy. The JSON report is written beside this file.
"""

from __future__ import annotations

from itertools import combinations
from pathlib import Path
import json
import math
import random
import numpy as np
import sympy as sp


def degree_bound(n, edges):
    degrees = [0] * n
    for u, v in edges:
        degrees[u] += 1
        degrees[v] += 1
    return max(degrees, default=0)


def weighted_laplacian(n, edges, weights):
    lap = np.zeros((n, n), dtype=float)
    for (u, v), weight in zip(edges, weights):
        lap[u, u] += weight
        lap[v, v] += weight
        lap[u, v] -= weight
        lap[v, u] -= weight
    return lap


def sparse_rows_from_graph(n, edges, weights, eta, scale):
    """Build B=Q/scale-I directly from graph input, with O(n+m) storage."""
    rows = [{} for _ in range(n)]
    degree_weights = [0.0] * n
    for (u, v), weight in zip(edges, weights):
        degree_weights[u] += weight
        degree_weights[v] += weight
        value = -eta * weight / scale
        rows[u][v] = rows[u].get(v, 0.0) + value
        rows[v][u] = rows[v].get(u, 0.0) + value
    for v in range(n):
        diagonal = (1.0 + eta * degree_weights[v]) / scale - 1.0
        if diagonal:
            rows[v][v] = diagonal
    return [tuple(sorted(row.items())) for row in rows]


def trace_power_dfs(rows, exponent):
    """Sum weights of rooted closed walks using an O(exponent) work stack.

    Each frame contains the current vertex, depth, product weight, and next
    outgoing-edge cursor. No list of walks or per-root DP table is retained.
    Kahan accumulation reduces rounding error without changing the space bound.
    """
    if exponent == 0:
        return float(len(rows)), {"maximum_stack_frames": 0, "closed_walks": len(rows), "frames_created": 0}
    total = correction = 0.0
    maximum_stack = closed_walks = frames_created = 0
    for root in range(len(rows)):
        stack = [[root, 0, 1.0, 0]]
        frames_created += 1
        maximum_stack = max(maximum_stack, 1)
        while stack:
            vertex, depth, weight, cursor = stack[-1]
            if depth == exponent:
                if vertex == root:
                    closed_walks += 1
                    adjusted = weight - correction
                    updated = total + adjusted
                    correction = (updated - total) - adjusted
                    total = updated
                stack.pop()
                continue
            if cursor == len(rows[vertex]):
                stack.pop()
                continue
            neighbor, edge_weight = rows[vertex][cursor]
            stack[-1][3] += 1
            stack.append([neighbor, depth + 1, weight * edge_weight, 0])
            frames_created += 1
            maximum_stack = max(maximum_stack, len(stack))
    assert maximum_stack <= exponent + 1
    return total, {"maximum_stack_frames": maximum_stack, "closed_walks": closed_walks, "frames_created": frames_created}


def make_examples():
    path = [(i, i + 1) for i in range(5)]
    cycle = [(i, (i + 1) % 7) for i in range(7)]
    # Outer pentagon, five spokes, and inner pentagram.
    petersen = [(i, (i + 1) % 5) for i in range(5)]
    petersen += [(i, i + 5) for i in range(5)]
    petersen += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    rng = random.Random(20261202)
    random_graph = [(i, i + 1) for i in range(7)]
    degrees = [1] + [2] * 6 + [1]
    candidates = list(combinations(range(8), 2))
    rng.shuffle(candidates)
    for u, v in candidates:
        if (u, v) not in random_graph and degrees[u] < 3 and degrees[v] < 3:
            random_graph.append((u, v))
            degrees[u] += 1
            degrees[v] += 1
    for name, n, edges in (
        ("path", 6, path),
        ("cycle", 7, cycle),
        ("Petersen", 10, petersen),
        ("seeded bounded-degree graph", 8, random_graph),
    ):
        weights = [1.0 + rng.randrange(9) / 8.0 for _ in edges]
        assert all(1.0 <= w <= 2.0 for w in weights)
        yield name, n, edges, weights


def test_logdet_example(name, n, edges, weights, delta):
    max_degree = degree_bound(n, edges)
    eta = delta / (4.0 * max_degree)
    scale = 1.0 + delta / 2.0
    rho = delta / (2.0 + delta)
    q = np.eye(n) + eta * weighted_laplacian(n, edges, weights)
    b = q / scale - np.eye(n)
    rows = sparse_rows_from_graph(n, edges, weights, eta, scale)
    rebuilt = np.zeros_like(b)
    for vertex, row in enumerate(rows):
        for neighbor, value in row:
            rebuilt[vertex, neighbor] = value
    assert np.allclose(rebuilt, b, rtol=0, atol=2e-15)
    assert max(map(len, rows)) <= max_degree + 1
    eigenvalues = np.linalg.eigvalsh(q)
    assert eigenvalues[0] >= 1.0 - 2e-14
    assert eigenvalues[-1] <= 1.0 + delta + 2e-14
    assert max(abs(np.linalg.eigvalsh(b))) <= rho + 2e-14
    sign, logdet = np.linalg.slogdet(q)
    assert sign == 1.0
    exact_normalized = float(logdet / n)
    approximation = math.log(scale)
    rows_report = []
    max_trace_error = 0.0
    total_frames = 0
    max_stack = 0
    for k in range(1, 9):
        trace, counts = trace_power_dfs(rows, k)
        reference_trace = float(np.trace(np.linalg.matrix_power(b, k)))
        trace_error = abs(trace - reference_trace)
        max_trace_error = max(max_trace_error, trace_error)
        assert trace_error <= 2e-11 * max(1.0, abs(reference_trace))
        approximation += ((-1) ** (k + 1)) * trace / (n * k)
        error = abs(approximation - exact_normalized)
        tail = rho ** (k + 1) / ((k + 1) * (1.0 - rho))
        assert error <= tail + 2e-13
        total_frames += counts["frames_created"]
        max_stack = max(max_stack, counts["maximum_stack_frames"])
        if k in (1, 2, 3, 4, 6, 8):
            rows_report.append({
                "truncation_order": k,
                "normalized_approximation": approximation,
                "absolute_normalized_error": error,
                "analytic_tail_bound": tail,
                "trace_reference_error": trace_error,
                "maximum_stack_frames": counts["maximum_stack_frames"],
            })
    return {
        "name": name,
        "vertices": n,
        "edges": len(edges),
        "maximum_degree": max_degree,
        "delta": delta,
        "eta": eta,
        "rho": rho,
        "spectrum_minimum": float(eigenvalues[0]),
        "spectrum_maximum": float(eigenvalues[-1]),
        "normalized_logdet_reference": exact_normalized,
        "maximum_trace_reference_error": max_trace_error,
        "maximum_stack_frames": max_stack,
        "total_dfs_frames_created": total_frames,
        "truncations": rows_report,
        "status": "PASS",
    }


def rooted_forest_check():
    n = 4
    edges = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
    weights = list(map(sp.Rational, [1, "3/2", 2, "5/4", "7/4"]))
    eta = sp.Rational(2, 7)
    q = sp.eye(n)
    for (u, v), weight in zip(edges, weights):
        q[u, u] += eta * weight
        q[v, v] += eta * weight
        q[u, v] -= eta * weight
        q[v, u] -= eta * weight
    forest_sum = sp.S.Zero
    forests = 0
    for mask in range(1 << len(edges)):
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        term = sp.S.One
        acyclic = True
        for j, ((u, v), weight) in enumerate(zip(edges, weights)):
            if (mask >> j) & 1:
                ru, rv = find(u), find(v)
                if ru == rv:
                    acyclic = False
                    break
                parent[ru] = rv
                term *= eta * weight
        if not acyclic:
            continue
        component_sizes = {}
        for v in range(n):
            root = find(v)
            component_sizes[root] = component_sizes.get(root, 0) + 1
        for size in component_sizes.values():
            term *= size
        forests += 1
        forest_sum += term
    determinant = sp.factor(q.det())
    forest_sum = sp.factor(forest_sum)
    assert determinant == forest_sum
    return {
        "name": "exact weighted rooted-forest identity",
        "vertices": n,
        "edges": len(edges),
        "edge_subsets_checked": 1 << len(edges),
        "forests": forests,
        "eta": str(eta),
        "determinant": str(determinant),
        "weighted_rooted_forest_sum": str(forest_sum),
        "status": "PASS",
    }


def main():
    tests = []
    for name, n, edges, weights in make_examples():
        for delta in (0.2, 1.0, 3.0):
            tests.append(test_logdet_example(name, n, edges, weights, delta))
    report = {
        "status": "PASS",
        "numpy_version": np.__version__,
        "sympy_version": sp.__version__,
        "scope": "Finite reference checks of closed-walk traces, normalized logdet approximation, the analytic truncation bound, and the rooted-forest determinant identity. No fast-backend or formal-verification claim.",
        "logdet_examples": tests,
        "rooted_forest": rooted_forest_check(),
    }
    destination = Path(__file__).with_name("logdet_approximation_results.json")
    destination.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": report["status"],
        "graph_parameter_examples": len(tests),
        "trace_powers_checked": 8 * len(tests),
        "maximum_stack_frames": max(t["maximum_stack_frames"] for t in tests),
        "largest_trace_reference_error": max(t["maximum_trace_reference_error"] for t in tests),
        "rooted_forest": report["rooted_forest"],
        "report": str(destination),
    }, indent=2))


if __name__ == "__main__":
    main()
