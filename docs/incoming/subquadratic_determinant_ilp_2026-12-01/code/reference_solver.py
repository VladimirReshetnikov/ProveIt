#!/usr/bin/env python3
"""Exact small-instance reference for the ellipsoid ILP dynamic program.

This is a correctness artifact, not the claimed fast implementation. It uses
quadratic sparse convolution instead of the imported fast min-plus algorithm.
The polynomial-time LP status computation is also not implemented: except
for trivial rank-zero/zero-column cases, callers must guarantee that the
objective is bounded above whenever an integer feasible point exists.

Requires Python 3.10+ and SymPy. Geometry and normalization are supplied by
the companion geometry_hash.py. All mathematical decisions use exact integers
or rationals; no floating-point comparison is used.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from typing import Dict, Iterable, Mapping, Optional, Sequence, Tuple

import sympy as sp

from geometry_hash import (
    build_ellipsoid,
    enumerate_ellipsoid,
    hash_vector,
    normalize_columns,
)

Vector = Tuple[int, ...]


@dataclass(frozen=True)
class Entry:
    """A finite DP value and a compressed witness."""

    value: int
    children: Optional[Tuple[Vector, Vector]] = None
    leaf_index: Optional[int] = None


def add_vectors(a: Vector, b: Vector) -> Vector:
    return tuple(x + y for x, y in zip(a, b))


def minplus_reference(
    left: Mapping[Vector, int],
    right: Mapping[Vector, int],
    targets: Optional[Iterable[Vector]] = None,
    *,
    encoded_witnesses: bool = True,
) -> Dict[Vector, Tuple[int, Vector, Vector]]:
    """Exact sparse min-plus convolution, evaluated by all pairs.

    The low-digit encoding explicitly verifies that a value-only integer
    convolution primitive can return an argmin without a separate search.
    Negative values are handled by Euclidean floor division and residue.
    """

    allowed = None if targets is None else set(targets)
    left_keys, right_keys = sorted(left), sorted(right)
    if not left_keys or not right_keys:
        return {}
    if not encoded_witnesses:
        output: Dict[Vector, Tuple[int, Vector, Vector]] = {}
        for u in left_keys:
            for v in right_keys:
                z = add_vectors(u, v)
                if allowed is not None and z not in allowed:
                    continue
                item = (int(left[u]) + int(right[v]), u, v)
                if z not in output or item < output[z]:
                    output[z] = item
        return output

    radix = max(len(left_keys), len(right_keys)) + 1
    scale = radix * radix
    encoded: Dict[Vector, int] = {}
    for i, u in enumerate(left_keys):
        a = scale * int(left[u]) + i * radix
        for j, v in enumerate(right_keys):
            z = add_vectors(u, v)
            if allowed is not None and z not in allowed:
                continue
            candidate = a + scale * int(right[v]) + j
            if z not in encoded or candidate < encoded[z]:
                encoded[z] = candidate
    output = {}
    for z, value in encoded.items():
        optimum, low_digits = divmod(value, scale)
        i, j = divmod(low_digits, radix)
        u, v = left_keys[i], right_keys[j]
        assert add_vectors(u, v) == z
        assert int(left[u]) + int(right[v]) == optimum
        output[z] = (optimum, u, v)
    return output


def hashed_minplus_reference(
    left: Mapping[Vector, int],
    right: Mapping[Vector, int],
    targets: Iterable[Vector],
    p: int,
    v: Sequence[int],
) -> Dict[Vector, Tuple[int, Vector, Vector]]:
    """Reference cyclic hashing reduction using occupied bucket pairs.

    The caller supplies a hash injective on targets union (left+right).
    This deliberately avoids allocating a large dense array in the validator.
    It has quadratic running time and does not establish the speedup.
    """

    left_keys, right_keys = sorted(left), sorted(right)
    if not left_keys or not right_keys:
        return {}
    radix = max(len(left_keys), len(right_keys)) + 1
    scale = radix * radix
    a_buckets: Dict[int, int] = {}
    b_buckets: Dict[int, int] = {}
    for i, u in enumerate(left_keys):
        h = int(hash_vector(u, p, v))
        value = scale * int(left[u]) + i * radix
        a_buckets[h] = min(value, a_buckets.get(h, value))
    for j, w in enumerate(right_keys):
        h = int(hash_vector(w, p, v))
        value = scale * int(right[w]) + j
        b_buckets[h] = min(value, b_buckets.get(h, value))
    cyclic: Dict[int, int] = {}
    for i, a in a_buckets.items():
        for j, b in b_buckets.items():
            k = (i + j) % p
            cyclic[k] = min(a + b, cyclic.get(k, a + b))
    output = {}
    for z in targets:
        z = tuple(map(int, z))
        h = int(hash_vector(z, p, v))
        if h not in cyclic:
            continue
        optimum, low_digits = divmod(cyclic[h], scale)
        i, j = divmod(low_digits, radix)
        u, w = left_keys[i], right_keys[j]
        if add_vectors(u, w) != z:
            raise ValueError("Hash is not injective on the required sum domain")
        assert int(left[u]) + int(right[w]) == optimum
        output[z] = (optimum, u, w)
    return output


def explicit_small_solution_bound(A: sp.Matrix, b: sp.Matrix) -> int:
    """Return (2*r*M+1)^r; a minimum-length finite optimum has length < it."""

    r = A.rows
    maximum = max([1] + [abs(int(t)) for t in A] + [abs(int(t)) for t in b])
    return (2 * r * maximum + 1) ** r


def solve_finite_ilp(
    A: Sequence[Sequence[int]],
    b: Sequence[int],
    c: Sequence[int],
    *,
    Q: Optional[sp.Matrix] = None,
    encoded_witnesses: bool = True,
) -> dict:
    """Maximize c*x over nonnegative integer x, assuming finite objective.

    A supplied Q is a positive-definite rational metric on NORMALIZED row
    coordinates and must put every normalized column in the unit ball.
    Without Q the companion exact ellipsoid construction is used.

    Returns status, objective, witness, and validation-oriented operation
    statistics. Compressed witness reconstruction uses only the DP DAG.
    """

    original_A = sp.Matrix(A)
    original_b = sp.Matrix(b)
    costs = [int(t) for t in c]
    if original_A.cols != len(costs) or original_A.rows != len(b):
        raise ValueError("Incompatible dimensions")
    if any(not t.is_Integer for t in original_A) or any(
        not t.is_Integer for t in original_b
    ):
        raise ValueError("A and b must be integral")
    normalized = normalize_columns(original_A, original_b)
    if not normalized["consistent"] or not normalized["lattice_feasible"]:
        return {"status": "infeasible", "reason": "row/lattice obstruction"}
    mat, rhs = sp.Matrix(normalized["A"]), sp.Matrix(normalized["b"])
    r, n = mat.shape
    if r == 0:
        if any(value > 0 for value in costs):
            return {"status": "unbounded", "reason": "rank-zero positive cost"}
        return {"status": "optimal", "objective": 0, "witness": [0] * n,
                "layers": 0, "state_counts": [1], "candidate_pairs": 0}
    columns = [tuple(int(mat[i, j]) for i in range(r)) for j in range(n)]
    zero = (0,) * r
    positive_zero = next((i for i, column in enumerate(columns)
                          if column == zero and costs[i] > 0), None)
    if positive_zero is not None:
        feasible = solve_finite_ilp(A, b, [0] * n, Q=Q,
                                   encoded_witnesses=encoded_witnesses)
        if feasible["status"] == "infeasible":
            return feasible
        ray = [0] * n
        ray[positive_zero] = 1
        return {"status": "unbounded", "reason": "positive-cost zero column",
                "feasible_witness": feasible["witness"], "improving_ray": ray}
    if Q is None:
        Q = sp.Matrix(build_ellipsoid(mat)["Q"])
    else:
        Q = sp.Matrix(Q)
    if Q.shape != (r, r) or Q != Q.T:
        raise ValueError("Q must be symmetric of the normalized row dimension")
    for j in range(1, r + 1):
        if Q[:j, :j].det() <= 0:
            raise ValueError("Q is not positive definite")
    if any((mat[:, j].T * Q * mat[:, j])[0] > 1 for j in range(n)):
        raise ValueError("A column is outside the asserted ellipsoid")

    bound = explicit_small_solution_bound(mat, rhs)
    k = (bound - 1).bit_length()
    states = []
    for j in range(k + 1):
        center = rhs / (2 ** j)
        points = enumerate_ellipsoid(mat, Q, center, 4 * r)
        states.append(set(tuple(map(int, point)) for point in points))
    tables: list[Dict[Vector, Entry]] = [{} for _ in range(k + 1)]
    padded_columns = [zero] + columns
    padded_costs = [0] + costs
    for index, (column, value) in enumerate(zip(padded_columns, padded_costs)):
        if column not in states[k]:
            continue
        previous = tables[k].get(column)
        if previous is None or value > previous.value:
            tables[k][column] = Entry(value=value, leaf_index=index - 1)

    candidate_pairs = 0
    for j in range(k - 1, -1, -1):
        child = tables[j + 1]
        negative_values = {z: -entry.value for z, entry in child.items()}
        candidate_pairs += len(child) ** 2
        convolved = minplus_reference(
            negative_values, negative_values, states[j],
            encoded_witnesses=encoded_witnesses,
        )
        tables[j] = {
            z: Entry(value=-value, children=(left, right))
            for z, (value, left, right) in convolved.items()
        }
    target = tuple(map(int, rhs))
    diagnostics = {
        "layers": k,
        "state_counts": [len(s) for s in states],
        "reachable_counts": [len(t) for t in tables],
        "candidate_pairs": candidate_pairs,
        "small_solution_bound": bound,
        "padded_leaf_count": 2 ** k,
        "normalized_rank": r,
        "metric": [[str(Q[i, j]) for j in range(r)] for i in range(r)],
    }
    if target not in tables[0]:
        return {"status": "infeasible", **diagnostics}

    # Propagate multiplicities through a DAG; do not materialize 2**k leaves.
    multiplicities: Dict[Vector, int] = {target: 1}
    visited_entries = 0
    for j in range(k):
        following: Dict[Vector, int] = defaultdict(int)
        for z, multiplicity in multiplicities.items():
            visited_entries += 1
            pair = tables[j][z].children
            assert pair is not None
            following[pair[0]] += multiplicity
            following[pair[1]] += multiplicity
        multiplicities = dict(following)
    witness = [0] * n
    for z, multiplicity in multiplicities.items():
        visited_entries += 1
        index = tables[k][z].leaf_index
        assert index is not None
        if index >= 0:
            witness[index] += multiplicity
    objective = tables[0][target].value
    assert original_A * sp.Matrix(witness) == original_b
    assert sum(a * x for a, x in zip(costs, witness)) == objective
    assert all(x >= 0 for x in witness)
    assert sum(witness) <= 2 ** k
    return {
        "status": "optimal", "objective": objective, "witness": witness,
        "witness_dag_entries": visited_entries, **diagnostics,
    }


def brute_force_nonnegative_columns(
    A: Sequence[Sequence[int]], b: Sequence[int], c: Sequence[int]
) -> dict:
    """Independent exhaustive validator for nonzero nonnegative columns."""

    rows = [list(map(int, row)) for row in A]
    rhs = tuple(map(int, b))
    r, n = len(rows), len(c)
    columns = [tuple(rows[i][j] for i in range(r)) for j in range(n)]
    if any(any(v < 0 for v in a) or not any(a) for a in columns):
        raise ValueError("Exhaustive helper needs nonzero nonnegative columns")
    best = None
    best_x = None

    def visit(j: int, remaining: Vector, value: int, prefix: list[int]) -> None:
        nonlocal best, best_x
        if j == n:
            if not any(remaining) and (best is None or value > best):
                best, best_x = value, list(prefix)
            return
        a = columns[j]
        maximum = min(remaining[i] // a[i] for i in range(r) if a[i] > 0)
        for count in range(maximum + 1):
            residual = tuple(remaining[i] - count * a[i] for i in range(r))
            visit(j + 1, residual, value + count * int(c[j]), prefix + [count])

    if any(v < 0 for v in rhs):
        return {"status": "infeasible"}
    visit(0, rhs, 0, [])
    if best is None:
        return {"status": "infeasible"}
    return {"status": "optimal", "objective": best, "witness": best_x}
