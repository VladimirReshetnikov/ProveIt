#!/usr/bin/env python3
"""Independent finite audit of the paper's static noncommutative path oracle.

Uses arbitrary 2-by-2 matrices modulo 101 (including singular matrices),
with independent labels for the two directions of every original edge.
No inverses, commutativity, or AnchorForest implementation are used.
The actual query is one centroid-tree LCA lookup and two stored products.
"""

from __future__ import annotations

import argparse
import json
import random
from pathlib import Path

MODULUS = 101
IDENTITY = (1, 0, 0, 1)


def multiply(a, b):
    return ((a[0]*b[0] + a[1]*b[2]) % MODULUS,
            (a[0]*b[1] + a[1]*b[3]) % MODULUS,
            (a[2]*b[0] + a[3]*b[2]) % MODULUS,
            (a[2]*b[1] + a[3]*b[3]) % MODULUS)


class Oracle:
    def __init__(self, adjacency, labels):
        n = len(adjacency)
        self.adjacency, self.labels = adjacency, labels
        self.up, self.down = ([[] for _ in range(n)], [[] for _ in range(n)])
        self.parent, self.depth = [-1]*n, [0]*n

        def decompose(vertices, parent, level):
            # A fresh DFS computes component sizes, then selects a centroid.
            start = next(iter(vertices))
            order, predecessors = [start], {start: -1}
            for u in order:
                for v in adjacency[u]:
                    if v in vertices and v != predecessors[u]:
                        predecessors[v] = u
                        order.append(v)
            sizes = {v: 1 for v in vertices}
            for v in reversed(order[1:]):
                sizes[predecessors[v]] += sizes[v]
            half = len(vertices)//2
            centroid = next(u for u in vertices
                            if len(vertices)-sizes[u] <= half
                            and all(sizes[v] <= half for v in adjacency[u]
                                    if predecessors.get(v) == u))
            self.parent[centroid] = parent
            self.depth[centroid] = level
            self.up[centroid].append(IDENTITY)
            self.down[centroid].append(IDENTITY)
            stack = [(centroid, -1)]
            while stack:
                u, p = stack.pop()
                for v in adjacency[u]:
                    if v not in vertices or v == p:
                        continue
                    self.down[v].append(multiply(self.down[u][level], labels[u, v]))
                    self.up[v].append(multiply(labels[v, u], self.up[u][level]))
                    stack.append((v, u))
            for neighbour in adjacency[centroid]:
                if neighbour not in vertices:
                    continue
                component, stack = set(), [neighbour]
                while stack:
                    u = stack.pop()
                    if u == centroid or u in component:
                        continue
                    component.add(u)
                    stack.extend(v for v in adjacency[u]
                                 if v in vertices and v != centroid)
                decompose(component, centroid, level+1)
            return centroid

        root = decompose(set(range(n)), -1, 0)
        children = [[] for _ in range(n)]
        for v, p in enumerate(self.parent):
            if p != -1:
                children[p].append(v)
        self.first, tour = [-1]*n, []

        def visit(u):
            self.first[u] = len(tour)
            tour.append(u)
            for v in children[u]:
                visit(v)
                tour.append(u)

        visit(root)
        self.rmq = [tour]
        span = 2
        while span <= len(tour):
            old, half = self.rmq[-1], span//2
            self.rmq.append([min((old[i], old[i+half]), key=self.depth.__getitem__)
                             for i in range(len(tour)-span+1)])
            span *= 2

    def query(self, u, v):
        lo, hi = sorted((self.first[u], self.first[v]))
        level = (hi-lo+1).bit_length()-1
        c = min((self.rmq[level][lo], self.rmq[level][hi-(1 << level)+1]),
                key=self.depth.__getitem__)
        d = self.depth[c]
        return multiply(self.up[u][d], self.down[v][d])

    def brute_query(self, start, target):
        stack = [(start, -1, IDENTITY)]
        while stack:
            u, p, product = stack.pop()
            if u == target:
                return product
            for v in self.adjacency[u]:
                if v != p:
                    stack.append((v, u, multiply(product, self.labels[u, v])))
        raise AssertionError("disconnected test tree")


def verify(seed=20261203, max_n=40, repetitions=5):
    rng = random.Random(seed)
    pairs = 0
    trees = 0
    for n in range(1, max_n+1):
        for _ in range(repetitions):
            adjacency, labels = [[] for _ in range(n)], {}
            for v in range(1, n):
                u = rng.randrange(v)
                adjacency[u].append(v)
                adjacency[v].append(u)
                for a, b in ((u, v), (v, u)):
                    labels[a, b] = tuple(rng.randrange(MODULUS) for _ in range(4))
            oracle = Oracle(adjacency, labels)
            for u in range(n):
                for v in range(n):
                    assert oracle.query(u, v) == oracle.brute_query(u, v)
                    pairs += 1
            trees += 1
    # Explicitly verify that this test algebra is noncommutative and non-group.
    a, b = (1, 1, 0, 1), (1, 0, 1, 1)
    assert multiply(a, b) != multiply(b, a)
    assert multiply((0, 0, 0, 0), IDENTITY) == (0, 0, 0, 0)
    return {"status": "passed", "seed": seed, "max_n": max_n,
            "repetitions_per_n": repetitions, "trees": trees,
            "ordered_vertex_pairs": pairs, "modulus": MODULUS,
            "algebra": "all 2-by-2 matrices; independent directed edge labels",
            "scope": "Finite randomized audit; not a proof for all monoids."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = verify()
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(encoded, encoding="utf-8")
    print(encoded, end="")
