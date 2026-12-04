#!/usr/bin/env python3
"""Independent exhaustive audit of AnchorForest's virtual-tree locality lemma.

No AnchorForest implementation is imported.  Every labelled tree on at most
``--max-n`` vertices is generated from its Pruefer sequence.  For every set of
terminals containing root 0, every possible insertion and its reverse deletion
are checked against the closure under all pairwise LCAs.

Run from the artifact root:
    python3 tests/verify_virtual_locality.py --max-n 6 \
        --output results/virtual_locality.json
"""

from __future__ import annotations

import argparse
import itertools
import json
from bisect import bisect_left
from pathlib import Path


def labelled_trees(n: int):
    if n == 1:
        yield [[]]
        return
    for code in itertools.product(range(n), repeat=n - 2):
        degree = [1] * n
        for u in code:
            degree[u] += 1
        adjacency = [[] for _ in range(n)]
        for u in code:
            v = next(i for i, d in enumerate(degree) if d == 1)
            adjacency[u].append(v)
            adjacency[v].append(u)
            degree[u] -= 1
            degree[v] -= 1
        u, v = [i for i, d in enumerate(degree) if d == 1]
        adjacency[u].append(v)
        adjacency[v].append(u)
        yield adjacency


def verify(max_n: int) -> dict:
    totals = {"trees": 0, "terminal_sets": 0, "insertions": 0, "deletions": 0}
    maxima = {
        "insertion_added_vertices": 0,
        "insertion_removed_edges": 0,
        "insertion_added_edges": 0,
        "deletion_removed_vertices": 0,
        "deletion_removed_edges": 0,
        "deletion_added_edges": 0,
    }
    rows = []
    for n in range(1, max_n + 1):
        row = {"n": n, "trees": 0, "terminal_sets": 0,
               "insertions": 0, "deletions": 0}
        for adjacency in labelled_trees(n):
            parent, depth, tin, tout = ([-1] * n, [0] * n, [0] * n, [0] * n)
            timer = 0

            def dfs(u, p):
                nonlocal timer
                parent[u] = p
                tin[u] = timer
                timer += 1
                for v in adjacency[u]:
                    if v != p:
                        depth[v] = depth[u] + 1
                        dfs(v, u)
                tout[u] = timer

            dfs(0, -1)

            def lca(u, v):
                while depth[u] > depth[v]:
                    u = parent[u]
                while depth[v] > depth[u]:
                    v = parent[v]
                while u != v:
                    u, v = parent[u], parent[v]
                return u

            def closure(terminals):
                vertices = set(terminals)
                for u, v in itertools.combinations(terminals, 2):
                    vertices.add(lca(u, v))
                edges = set()
                for u in vertices - {0}:
                    p = parent[u]
                    while p not in vertices:
                        p = parent[p]
                    edges.add((p, u))
                return vertices, edges

            for mask in range(1 << (n - 1)):
                terminals = {0} | {
                    i + 1 for i in range(n - 1) if (mask >> i) & 1
                }
                vertices, edges = closure(terminals)
                ordered = sorted(terminals, key=tin.__getitem__)
                times = [tin[u] for u in ordered]
                hull = set()
                for u in terminals:
                    while u != -1:
                        hull.add(u)
                        u = parent[u]
                for x in set(range(n)) - terminals:
                    index = bisect_left(times, tin[x])
                    pred = ordered[index - 1]
                    succ = ordered[index % len(ordered)]
                    projection = max((lca(x, pred), lca(x, succ)),
                                     key=depth.__getitem__)
                    expected_projection = x
                    while expected_projection not in hull:
                        expected_projection = parent[expected_projection]
                    assert projection == expected_projection
                    new_vertices, new_edges = closure(terminals | {x})
                    assert new_vertices - vertices <= {x, projection}
                    assert len(new_vertices - vertices) <= 2
                    assert len(edges - new_edges) <= 1
                    assert len(new_edges - edges) <= 3

                    # Construct the new virtual tree by the proposed local
                    # split-and-attach rule, rather than by its definition.
                    local_vertices, local_edges = set(vertices), set(edges)
                    if x not in local_vertices:
                        if projection not in local_vertices:
                            y = min((v for v in local_vertices
                                     if tin[projection] <= tin[v] < tout[projection]),
                                    key=tin.__getitem__)
                            p = next(p for p, v in local_edges if v == y)
                            local_edges.remove((p, y))
                            local_edges.update({(p, projection), (projection, y)})
                            local_vertices.add(projection)
                        if x != projection:
                            local_vertices.add(x)
                            local_edges.add((projection, x))
                    assert (local_vertices, local_edges) == (new_vertices, new_edges)

                    # Reverse the insertion with at most two suppressions.
                    def children(v):
                        return [q for p, q in local_edges if p == v]

                    def suppress(v):
                        p = next(p for p, q in local_edges if q == v)
                        child = children(v)
                        assert len(child) <= 1
                        local_edges.remove((p, v))
                        if child:
                            q = child[0]
                            local_edges.remove((v, q))
                            local_edges.add((p, q))
                        local_vertices.remove(v)
                        return p

                    kids = children(x)
                    if len(kids) <= 1:
                        p = suppress(x)
                        if (not kids and p != 0 and p not in terminals
                                and len(children(p)) == 1):
                            suppress(p)
                    assert (local_vertices, local_edges) == (vertices, edges)
                    assert len(new_vertices - local_vertices) <= 2
                    assert len(new_edges - local_edges) <= 3
                    assert len(local_edges - new_edges) <= 1
                    values = {
                        "insertion_added_vertices": len(new_vertices - vertices),
                        "insertion_removed_edges": len(edges - new_edges),
                        "insertion_added_edges": len(new_edges - edges),
                        "deletion_removed_vertices": len(new_vertices - vertices),
                        "deletion_removed_edges": len(new_edges - edges),
                        "deletion_added_edges": len(edges - new_edges),
                    }
                    for name, value in values.items():
                        maxima[name] = max(maxima[name], value)
                    row["insertions"] += 1
                    row["deletions"] += 1
                row["terminal_sets"] += 1
            row["trees"] += 1
        for key in totals:
            totals[key] += row[key]
        rows.append(row)
    return {"status": "passed", "max_n": max_n, "totals": totals,
            "observed_maxima": maxima, "by_n": rows,
            "scope": "Exhaustive finite audit; not a proof for all n.",
            "checks": ["cyclic-predecessor/successor projection",
                       "all-pairs-LCA closure oracle",
                       "local split-and-attach insertion",
                       "at-most-two-suppression reverse deletion",
                       "constant vertex and edge rewrite bounds"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=6)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not 1 <= args.max_n <= 8:
        parser.error("--max-n must lie in 1..8 (the enumeration grows rapidly)")
    result = verify(args.max_n)
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(encoded, encoding="utf-8")
    print(encoded, end="")
