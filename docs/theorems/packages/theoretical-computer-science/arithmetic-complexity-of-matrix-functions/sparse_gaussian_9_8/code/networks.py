"""Explicit bounded-degree Gaussian networks and exact reference algorithms.

The reference implementation is not a fast matrix-multiplication backend.
Its recursive separators implement the mathematical elimination schedule;
SymPy performs the small dense algebra exactly.  Vertex labels and every
separator are fixed independently of edge weights.
"""

from __future__ import annotations

import math
import random
from typing import Any


def build_network(m: int, kind: str = "triangle") -> dict[str, Any]:
    """Return the ordered dyadic incidence-tree construction.

    ``m`` must be a positive power of two.  ``kind='triangle'`` starts from
    K_{m,m,m}; ``kind='path'`` retains AB and BC only.  Each original vertex
    of degree d is replaced by a full binary tree with d incidence leaves.
    Every edge tuple is (u, v, role, i, j), where role is tree/AB/BC/CA and
    (i,j) gives the original matrix coordinates for external edges.

    ``clusters`` and ``roots`` have keys (layer, original_index).
    ``external_edges[role][i][j]`` is an edge index.  ``crossbars`` gives
    the recursive separation metadata for the triangle family.  It is empty
    for the supplemental path family: its outer roots coincide with roots
    of incidence subtrees, so that family uses a different top separation.
    """
    if not isinstance(m, int) or m < 1 or m & (m - 1):
        raise ValueError("m must be a positive power of two")
    if kind not in ("triangle", "path"):
        raise ValueError("kind must be 'triangle' or 'path'")
    height = m.bit_length() - 1
    layers = ("A", "B", "C")
    pairs = [("A", "B", "AB"), ("B", "C", "BC")]
    if kind == "triangle":
        pairs.append(("C", "A", "CA"))
    neighbors = {a: [] for a in layers}
    for a, b, _ in pairs:
        neighbors[a].append(b)
        neighbors[b].append(a)
    for a in layers:
        neighbors[a].sort()

    nodes: list[tuple[Any, ...]] = []
    edges: list[tuple[int, int, str, int, int]] = []
    clusters: dict[tuple[str, int], list[int]] = {}
    roots: dict[tuple[str, int], int] = {}
    incidence_nodes: dict[tuple[str, int, str, str], int] = {}
    external_edges: dict[str, list[list[int]]] = {}

    def add_node(label: tuple[Any, ...], cluster: tuple[str, int]) -> int:
        index = len(nodes)
        nodes.append(label)
        clusters[cluster].append(index)
        return index

    def incidence_tree(a: str, i: int, b: str, prefix: str) -> int:
        root = add_node(("incidence", a, i, b, prefix), (a, i))
        incidence_nodes[a, i, b, prefix] = root
        if len(prefix) < height:
            for bit in ("0", "1"):
                child = incidence_tree(a, i, b, prefix + bit)
                edges.append((root, child, "tree", i, -1))
        return root

    for a in layers:
        for i in range(m):
            clusters[a, i] = []
            if len(neighbors[a]) == 2:
                root = add_node(("hub", a, i), (a, i))
                roots[a, i] = root
                for b in neighbors[a]:
                    child = incidence_tree(a, i, b, "")
                    edges.append((root, child, "tree", i, -1))
            else:
                b = neighbors[a][0]
                roots[a, i] = incidence_tree(a, i, b, "")

    def leaf_bits(i: int) -> str:
        return format(i, f"0{height}b") if height else ""

    for a, b, role in pairs:
        matrix = [[-1] * m for _ in range(m)]
        for i in range(m):
            for j in range(m):
                u = incidence_nodes[a, i, b, leaf_bits(j)]
                v = incidence_nodes[b, j, a, leaf_bits(i)]
                matrix[i][j] = len(edges)
                edges.append((u, v, role, i, j))
        external_edges[role] = matrix

    def make_crossbar(a: str, b: str, role: str, rows: tuple[int, ...],
                      cols: tuple[int, ...], row_prefix: str,
                      col_prefix: str) -> dict[str, Any]:
        r = len(rows)
        separator = ([incidence_nodes[a, i, b, row_prefix] for i in rows]
                     + [incidence_nodes[b, j, a, col_prefix] for j in cols])
        if row_prefix:
            boundary = ([incidence_nodes[a, i, b, row_prefix[:-1]] for i in rows]
                        + [incidence_nodes[b, j, a, col_prefix[:-1]] for j in cols])
        else:
            boundary = [roots[a, i] for i in rows] + [roots[b, j] for j in cols]
        children = []
        if r > 1:
            half = r // 2
            for row_bit in range(2):
                child_rows = rows[row_bit * half:(row_bit + 1) * half]
                for col_bit in range(2):
                    child_cols = cols[col_bit * half:(col_bit + 1) * half]
                    children.append(make_crossbar(
                        a, b, role, child_rows, child_cols,
                        row_prefix + str(col_bit), col_prefix + str(row_bit)))
        return {"row_layer": a, "col_layer": b, "role": role,
                "scale": r, "rows": rows, "cols": cols,
                "row_prefix": row_prefix, "col_prefix": col_prefix,
                "separator": separator, "boundary": boundary,
                "vertex_count": 4 * r * r - 2 * r, "children": children}

    crossbars = []
    if kind == "triangle":
        indices = tuple(range(m))
        crossbars = [make_crossbar(a, b, role, indices, indices, "", "")
                     for a, b, role in pairs]
    role_edges = {role: [] for role in ("tree", "AB", "BC", "CA")}
    for k, (_, _, role, _, _) in enumerate(edges):
        role_edges[role].append(k)
    return {"m": m, "kind": kind, "n": len(nodes), "nodes": nodes,
            "edges": edges, "edge_roles": [e[2] for e in edges],
            "clusters": clusters, "roots": roots,
            "incidence_nodes": incidence_nodes, "external_edges": external_edges,
            "role_edges": role_edges, "tree_edges": role_edges["tree"],
            "top_separator": [roots[a, i] for a in layers for i in range(m)],
            "crossbars": crossbars}


def crossbar_vertices(bar: dict[str, Any]) -> list[int]:
    """Materialize a crossbar's vertices for structural verification only."""
    out = list(bar["separator"])
    for child in bar["children"]:
        out.extend(crossbar_vertices(child))
    return out


def _sparse_precision(network: dict[str, Any], conductances=None,
                      masses=None, eta=1):
    import sympy as sp
    n = network["n"]
    if conductances is None:
        conductances = [1] * len(network["edges"])
    if masses is None:
        masses = [1] * n
    if len(conductances) != len(network["edges"]) or len(masses) != n:
        raise ValueError("wrong conductance or mass vector length")
    eta = sp.sympify(eta)
    rows = [{i: sp.sympify(masses[i])} for i in range(n)]
    for e, (u, v, _, _, _) in enumerate(network["edges"]):
        w = eta * sp.sympify(conductances[e])
        rows[u][u] += w
        rows[v][v] += w
        rows[u][v] = rows[u].get(v, sp.S.Zero) - w
        rows[v][u] = rows[v].get(u, sp.S.Zero) - w
    return rows


def precision_matrix(network: dict[str, Any], conductances=None,
                     masses=None, eta=1):
    """Build Q=diag(masses)+eta*L exactly as a dense SymPy matrix."""
    import sympy as sp
    rows = _sparse_precision(network, conductances, masses, eta)
    n = network["n"]
    return sp.Matrix(n, n, lambda i, j: rows[i].get(j, sp.S.Zero))


def nested_schur(network: dict[str, Any], conductances=None,
                 masses=None, eta=1) -> dict[str, Any]:
    """Exact recursive elimination on the triangle family.

    Returns its determinant and the Schur complement on the original
    roots.  A subtree passes only its determinant factor and its additive
    Schur update on its explicit external boundary.  Boundary diagonals
    are never counted twice.  Positive masses and conductances ensure all
    pivots exist; other inputs are accepted only when these pivots exist.
    """
    import sympy as sp
    if network["kind"] != "triangle":
        raise ValueError("nested_schur uses the triangle-family decomposition")
    rows = _sparse_precision(network, conductances, masses, eta)
    dimensions = []
    front_dimensions = []

    def block(rr, cc):
        return sp.Matrix(len(rr), len(cc),
                         lambda i, j: rows[rr[i]].get(cc[j], sp.S.Zero))

    def add_update(target, order, boundary, update):
        positions = {vertex: i for i, vertex in enumerate(order)}
        for i, u in enumerate(boundary):
            for j, v in enumerate(boundary):
                target[positions[u], positions[v]] += update[i, j]

    def eliminate(bar):
        separator = bar["separator"]
        boundary = bar["boundary"]
        current = block(separator, separator)
        factor = sp.S.One
        for child in bar["children"]:
            child_factor, child_boundary, child_update = eliminate(child)
            factor *= child_factor
            add_update(current, separator, child_boundary, child_update)
        dimensions.append(len(separator))
        front_dimensions.append(len(separator) + len(boundary))
        determinant = current.det(method="domain-ge")
        coupling = block(separator, boundary)
        update = -coupling.T * current.inv(method="DM") * coupling
        return factor * determinant, boundary, update

    top = network["top_separator"]
    schur = block(top, top)
    factor = sp.S.One
    for bar in network["crossbars"]:
        bar_factor, bar_boundary, bar_update = eliminate(bar)
        factor *= bar_factor
        add_update(schur, top, bar_boundary, bar_update)
    dimensions.append(len(top))
    front_dimensions.append(len(top))
    determinant = sp.cancel(factor * schur.det(method="domain-ge"))
    return {"determinant": determinant, "schur": schur,
            "terminal_order": list(top), "elimination_dimensions": dimensions,
            "front_dimensions": front_dimensions,
            "max_front_size": max(front_dimensions),
            "max_eliminated_block": max(dimensions),
            "sum_cubic_work": sum(d ** 3 for d in dimensions)}


def nested_determinant(network: dict[str, Any], conductances=None,
                       masses=None, eta=1):
    """Convenience wrapper returning the exact determinant alone."""
    return nested_schur(network, conductances, masses, eta)["determinant"]


def approximate_covariances(network: dict[str, Any], pairs,
                           conductances=None, masses=None, eta=1.0,
                           epsilon=0.1, delta=0.05, seed=0):
    """Reference randomized additive covariance estimator.

    The proof applies to exact real arithmetic; this demonstration uses
    Python float and does not claim validated floating-point rounding.
    Weights and masses must belong to [1,2], eta>=0.  It never forms Q^-1.
    """
    import numpy as np
    n = network["n"]
    pairs = list(pairs)
    if not pairs:
        return {"estimates": [], "samples": 0, "iterations": 0}
    if not (0 < epsilon < 1 and 0 < delta < 1 and eta >= 0):
        raise ValueError("require 0<epsilon,delta<1 and eta>=0")
    weights = np.array(conductances if conductances is not None
                       else [1.0] * len(network["edges"]), dtype=float)
    mass = np.array(masses if masses is not None else [1.0] * n, dtype=float)
    if weights.shape != (len(network["edges"]),) or mass.shape != (n,):
        raise ValueError("wrong conductance or mass vector length")
    if np.any(weights < 1) or np.any(weights > 2) or np.any(mass < 1) or np.any(mass > 2):
        raise ValueError("weights and masses must lie in [1,2]")
    if any(i < 0 or i >= n or j < 0 or j >= n for i, j in pairs):
        raise ValueError("pair outside vertex set")
    max_mass = float(np.max(mass))
    kappa = max_mass + 12 * float(eta)
    if kappa == 1.0:
        return {"estimates": [float(i == j) for i, j in pairs],
                "samples": 0, "iterations": 0}
    rho = 1 - 1 / kappa
    iterations = max(1, math.ceil(math.log(2 / epsilon) / -math.log(rho)))
    samples = math.ceil(8 / epsilon ** 2 * math.log(2 * len(pairs) / delta))
    uu = np.array([e[0] for e in network["edges"]], dtype=int)
    vv = np.array([e[1] for e in network["edges"]], dtype=int)
    pp = np.array([p[0] for p in pairs], dtype=int)
    qq = np.array([p[1] for p in pairs], dtype=int)
    diagonal = mass.copy()
    np.add.at(diagonal, uu, float(eta) * weights)
    np.add.at(diagonal, vv, float(eta) * weights)
    r_diagonal = 1 - diagonal / kappa
    r_weight = float(eta) * weights / kappa
    rng = np.random.default_rng(seed)
    estimates = np.zeros(len(pairs))
    for _ in range(samples):
        z = 2 * rng.integers(0, 2, size=n) - 1
        v = z.astype(float)
        y = np.zeros(n)
        for _ in range(iterations):
            y += v / kappa
            new = r_diagonal * v
            np.add.at(new, uu, r_weight * v[vv])
            np.add.at(new, vv, r_weight * v[uu])
            v = new
        estimates += y[pp] * z[qq]
    return {"estimates": (estimates / samples).tolist(), "samples": samples,
            "iterations": iterations, "kappa": kappa, "rho": rho}
