#!/usr/bin/env python3
"""Finite checks for the subcubic tensor-contraction boundary.

Requires NetworkX (tested with 3.7).  This is a reference checker: it does
not implement or benchmark the imported fast matrix multiplication theorem.
All arithmetic assertions use integers or exact fractions.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import random

import networkx as nx


def omega(a, b, c):
    """The accepted rectangular formula, including zero dimensions."""
    x, y, z = sorted(map(Fraction, (a, b, c)), reverse=True)
    if z == 0:
        return x + y
    return x + y + max(Fraction(0), (x + y) * z - x * y) ** 2 / (4*x*y*z)


def k4_branch_sets(graph):
    """Independent exhaustive minor test using disjoint connected branch sets."""
    vertices = list(graph)
    n = len(vertices)
    if n < 4:
        return None
    adjacency = [sum(1 << vertices.index(v) for v in graph[u]) for u in vertices]

    def connected(mask):
        reached = mask & -mask
        old = 0
        while reached != old:
            old = reached
            neighbors = 0
            for i in range(n):
                if (reached >> i) & 1:
                    neighbors |= adjacency[i]
            reached |= neighbors & mask
        return reached == mask

    masks = [m for m in range(1, 1 << n) if connected(m)]
    neighborhoods = {}
    for mask in masks:
        neighborhood = 0
        for i in range(n):
            if (mask >> i) & 1:
                neighborhood |= adjacency[i]
        neighborhoods[mask] = neighborhood
    compatibility = {
        a: [b for b in masks if b > a and not (a & b)
            and neighborhoods[a] & b] for a in masks
    }
    for a in masks:
        for b in compatibility[a]:
            for c in compatibility[b]:
                if c & a or not (neighborhoods[a] & c):
                    continue
                for d in compatibility[c]:
                    if d & (a | b):
                        continue
                    if neighborhoods[a] & d and neighborhoods[b] & d:
                        return [[vertices[i] for i in range(n) if (s >> i) & 1]
                                for s in (a, b, c, d)]
    return None


def is_cactus(graph):
    for component in nx.biconnected_components(graph):
        block = graph.subgraph(component)
        if len(component) == 2:
            continue
        if block.number_of_edges() != len(component):
            return False
    return True


def theta_certificate(graph):
    """Find three internally disjoint simple paths with common endpoints."""
    for u, v in combinations(graph.nodes, 2):
        if graph.degree(u) < 3 or graph.degree(v) < 3:
            continue
        paths = list(nx.all_simple_paths(graph, u, v))
        for chosen in combinations(paths, 3):
            interiors = [set(p[1:-1]) for p in chosen]
            if any(interiors[i] & interiors[j] for i, j in combinations(range(3), 2)):
                continue
            edges = [{tuple(sorted(e)) for e in zip(p, p[1:])} for p in chosen]
            if any(edges[i] & edges[j] for i, j in combinations(range(3), 2)):
                continue
            return [list(p) for p in chosen]
    return None


def reduction_schedule(graph):
    """Contract all parallel edges of a pair; never create a tensor of order >3."""
    current = nx.MultiGraph(graph)
    clusters = {v: [v] for v in current}
    steps = []
    next_vertex = max(graph.nodes, default=-1) + 1
    while len(current) > 1:
        eligible = [v for v in current if len(set(current.neighbors(v))) <= 2]
        if not eligible:
            break
        v = min(eligible)
        neighbors = sorted(set(current.neighbors(v)))
        if not neighbors:
            raise AssertionError("A connected network acquired an isolated factor")
        if current.degree(v) <= 2:
            u = neighbors[0]
        else:
            u = next(u for u in neighbors if current.number_of_edges(u, v) >= 2)
        common = current.number_of_edges(u, v)
        shape = [current.degree(u)-common, common, current.degree(v)-common]
        exponent = omega(*shape)
        assert shape[0] + shape[2] <= 3
        assert exponent <= Fraction(25, 8)
        w = next_vertex
        next_vertex += 1
        steps.append({"left": u, "right": v, "new": w,
                      "clusters": [clusters[u], clusters[v]],
                      "shape": shape, "exponent": str(exponent)})
        new_edges = []
        for endpoint in (u, v):
            for neighbor in set(current.neighbors(endpoint)):
                if neighbor not in (u, v):
                    new_edges.extend([neighbor] * current.number_of_edges(endpoint, neighbor))
        current.remove_nodes_from([u, v])
        current.add_node(w)
        current.add_edges_from((w, x) for x in new_edges)
        clusters[w] = sorted(clusters.pop(u) + clusters.pop(v))
        assert max(dict(current.degree()).values(), default=0) <= 3
        assert nx.is_connected(current)
    return steps, len(current) <= 1


def finite_contraction_check(graph, steps, rng, dimension=2):
    """Compare schedule contraction with independent enumeration of edge labels."""
    edges = sorted(tuple(sorted(e)) for e in graph.edges)
    tensors = {}
    for v in graph:
        indices = [i for i, e in enumerate(edges) if v in e]
        values = {x: rng.randint(-2, 2) for x in product(range(dimension), repeat=len(indices))}
        tensors[v] = (indices, values)
    brute = 0
    for edge_values in product(range(dimension), repeat=len(edges)):
        term = 1
        for indices, values in tensors.values():
            term *= values[tuple(edge_values[i] for i in indices)]
        brute += term
    for step in steps:
        ia, a = tensors.pop(step["left"])
        ib, b = tensors.pop(step["right"])
        common = sorted(set(ia) & set(ib))
        outside = sorted(set(ia) ^ set(ib))
        c = {}
        for values_out in product(range(dimension), repeat=len(outside)):
            env = dict(zip(outside, values_out))
            total = 0
            for values_in in product(range(dimension), repeat=len(common)):
                env.update(zip(common, values_in))
                total += a[tuple(env[i] for i in ia)] * b[tuple(env[i] for i in ib)]
            c[values_out] = total
        tensors[step["new"]] = (outside, c)
    assert len(tensors) == 1
    indices, values = next(iter(tensors.values()))
    assert not indices
    assert values[()] == brute


def check_theta_identity(rng, dimension=3):
    d = dimension
    a = {(x,y,z): rng.randint(-3,3) for x,y,z in product(range(d),repeat=3)}
    b = {(x,t,z): rng.randint(-3,3) for x,t,z in product(range(d),repeat=3)}
    m = {(y,t): rng.randint(-3,3) for y,t in product(range(d),repeat=2)}
    # A diamond network, with the second length-two path fixed to an identity.
    direct = sum(a[x,y,z]*m[y,t]*b[x,t,w]*(z == w)
                 for x,y,z,t,w in product(range(d),repeat=5))
    # Rectangular trace, shapes (d^2,d,d).
    trace = sum(a[x,y,z]*m[y,t]*b[x,t,z]
                for x,z,y,t in product(range(d),repeat=4))
    assert direct == trace
    return direct


def check_tetrahedron_routing(rng, q=2):
    d = q*q
    big = d*q
    A = [[rng.randint(-2,2) for j in range(big)] for i in range(big)]
    B = [[rng.randint(-2,2) for j in range(big)] for i in range(big)]
    C = [[rng.randint(-2,2) for j in range(big)] for i in range(big)]
    # Construct the original four local tensors explicitly, before any routing.
    T1 = {(x,y,s): A[x*q+s//q][y*q+s%q]
          for x,y,s in product(range(d),repeat=3)}
    T2 = {(x,z,t): C[z*q+t%q][x*q+t//q]
          for x,z,t in product(range(d),repeat=3)}
    T3 = {(y,z,u): B[y*q+u//q][z*q+u%q]
          for y,z,u in product(range(d),repeat=3)}
    R = {(s,t,u): int(s//q == t//q and s%q == u//q and t%q == u%q)
         for s,t,u in product(range(d),repeat=3)}
    full_contraction = sum(T1[x,y,s]*T2[x,z,t]*T3[y,z,u]*R[s,t,u]
                           for x,y,z,s,t,u in product(range(d),repeat=6))
    # Edge coordinates: 12=x, 13=y, 23=z, 14=(a,b), 24=(a,c), 34=(b,c).
    routed = sum(A[x*q+a][y*q+b] * B[y*q+b][z*q+c] * C[z*q+c][x*q+a]
                 for x,y,z in product(range(d),repeat=3)
                 for a,b,c in product(range(q),repeat=3))
    trace = sum(A[i][j]*B[j][k]*C[k][i]
                for i,j,k in product(range(big),repeat=3))
    assert full_contraction == routed == trace
    for prime in (2,3,5,7):
        modular_contraction = 0
        for x,y,z,s,t,u in product(range(d),repeat=6):
            term = ((T1[x,y,s] % prime)*(T2[x,z,t] % prime)
                    *(T3[y,z,u] % prime)*R[s,t,u]) % prime
            modular_contraction = (modular_contraction + term) % prime
        modular_trace = sum((A[i][j] % prime)*(B[j][k] % prime)*(C[k][i] % prime)
                            for i,j,k in product(range(big),repeat=3)) % prime
        assert modular_contraction == modular_trace == trace % prime
    return {"bond_dimension": d, "matrix_dimension": big,
            "six_edge_assignments_enumerated": d**6,
            "nonzero_routing_tensor_entries": sum(R.values()),
            "full_contraction": full_contraction, "trace": trace,
            "finite_fields_checked": [2,3,5,7]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", default=str(Path(__file__).resolve().parents[1] / "verification" / "graph_boundary_checks.json"))
    args = parser.parse_args()
    rng = random.Random(20261202)
    counts = Counter()
    shape_counts = Counter()
    records = []
    for atlas_id, graph in enumerate(nx.graph_atlas_g()):
        if not graph or not nx.is_connected(graph):
            continue
        if max(dict(graph.degree()).values(), default=0) > 3:
            continue
        minor = k4_branch_sets(graph)
        cactus = is_cactus(graph)
        theta = theta_certificate(graph)
        steps, finished = reduction_schedule(graph)
        assert finished == (minor is None)
        assert (theta is None) == cactus
        if finished:
            finite_contraction_check(graph, steps, rng)
            counts["finite_contractions_checked"] += 1
        for step in steps:
            shape_counts[tuple(step["shape"])] += 1
        degree = max(dict(graph.degree()).values(), default=0)
        if minor:
            category = "K4_minor_lower_27_over_8"
        elif not cactus:
            category = "noncactus_K4_free_exact_25_over_8"
        elif degree == 3:
            category = "cactus_degree3_exact_3"
        elif graph.number_of_edges() == len(graph):
            category = "cycle_exact_9_over_4"
        else:
            category = "tree_exact_max_degree"
        counts[category] += 1
        counts["graphs_checked"] += 1
        records.append({"atlas_id": atlas_id, "vertices": len(graph),
                        "edges": [list(e) for e in sorted(graph.edges)],
                        "max_degree": degree, "category": category,
                        "k4_branch_sets": minor, "theta_paths": theta,
                        "contraction_steps": steps})
    theta_values = [check_theta_identity(rng) for _ in range(5)]
    tetrahedron = [check_tetrahedron_routing(rng) for _ in range(5)]
    result = {
        "status": "PASS", "seed": 20261202,
        "networkx_version": nx.__version__,
        "scope": "Every connected simple unlabeled graph on 1 to 7 vertices with maximum degree at most 3 in the NetworkX graph atlas",
        "verification_limit": "Finite reference identities and graph certificates only; no fast matrix multiplication implementation, asymptotic lower bound, or Lean proof is certified by this program.",
        "counts": dict(sorted(counts.items())),
        "contraction_shapes": [{"shape": list(s), "exponent": str(omega(*s)), "occurrences": n}
                               for s,n in sorted(shape_counts.items())],
        "theta_identity_values": theta_values,
        "tetrahedron_routing": tetrahedron,
        "graphs": records,
    }
    out = Path(args.output)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "counts": result["counts"],
                      "output": str(out), "theta_checks": len(theta_values),
                      "tetrahedron_checks": len(tetrahedron)}, indent=2))


if __name__ == "__main__":
    main()
