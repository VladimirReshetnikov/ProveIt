"""Primitive-count experiments, not a wall-clock performance claim.

Run: python benchmark.py --output ../benchmark.json

1. Uniformly subdivide unchanged paths while keeping the same relevant
   topology and operation sequence. Sparse primitive counts must be identical.
2. Query many arbitrary vertices in binary baselines of increasing size at
   fixed current k. Include a full-size link-cut comparator using the same
   backend and count both rotations and access-loop iterations. The sparse
   wrapper has real overhead, so no pointwise performance dominance is claimed.
"""

import argparse
import json
import random
from pathlib import Path

from deviation_forest import (Counters, CycleError, DeviationForest, StaticTree,
                               _LCTNode, _LinkCut)


class FullForest:
    """Same link-cut implementation on every baseline vertex and edge."""
    def __init__(self, base):
        self.stats = Counters()
        self.lct = _LinkCut(self.stats)
        self.nodes = [_LCTNode() for _ in range(base.n)]
        self.edges = {}
        # Start with singleton preferred paths: parent pointers are path-parent
        # links, not auxiliary-tree child pointers. This costs O(n) to construct.
        for child in range(base.n):
            if child == base.root:
                continue
            parent = base.parent[child]
            key = base.key(parent, child)
            edge = _LCTNode(base.weights[key])
            self.nodes[child].parent = edge
            edge.parent = self.nodes[parent]
            self.edges[key] = edge

    def set_edge(self, u, v, weight):
        key = StaticTree.key(u, v)
        old = self.edges.get(key)
        if old is not None and weight is not None:
            self.lct.set_value(old, weight)
        elif old is not None:
            self.lct.cut_adjacent(self.nodes[u], old)
            self.lct.cut_adjacent(old, self.nodes[v])
            del self.edges[key]
        elif weight is not None:
            if self.lct.connected(self.nodes[u], self.nodes[v]):
                raise CycleError()
            edge = _LCTNode(weight)
            self.lct.link_known_separate(self.nodes[u], edge)
            self.lct.link_known_separate(edge, self.nodes[v])
            self.edges[key] = edge

    def path_sum(self, u, v):
        if not self.lct.connected(self.nodes[u], self.nodes[v]):
            return None
        return self.lct.path_sum_known_connected(self.nodes[u], self.nodes[v])


def clear_stats(stats):
    for name in vars(stats):
        setattr(stats, name, 0)


def count_summary(stats, operations):
    d = stats.as_dict()
    d["lct_rotations_per_public_operation"] = round(d["lct_rotations"] / operations, 3)
    d["lct_access_steps_per_public_operation"] = round(d["lct_access_steps"] / operations, 3)
    return d


def subdivided_tree(spacing, anchors=64):
    edges, positions = [], [0]
    next_id = 1
    for _ in range(1, anchors):
        previous = positions[-1]
        for _ in range(spacing):
            edges.append((previous, next_id, 1))
            previous, next_id = next_id, next_id + 1
        positions.append(previous)
    leaves = []
    for anchor in positions:
        leaves.append(next_id)
        edges.append((anchor, next_id, 1))
        next_id += 1
    return StaticTree(next_id, edges), positions, leaves


def subdivision_experiment(query_count=800):
    rng = random.Random(404)
    abstract_queries = [(rng.randrange(128), rng.randrange(128)) for _ in range(query_count)]
    rows = []
    fingerprints = []
    for spacing in [1, 4, 16, 64, 256]:
        base, anchors, leaves = subdivided_tree(spacing)
        sparse, full = DeviationForest(base), FullForest(base)
        names = anchors + leaves
        for i in range(8):
            sparse.set_edge(anchors[i], leaves[i], 2)
            full.set_edge(anchors[i], leaves[i], 2)
        clear_stats(sparse.stats)
        clear_stats(full.stats)
        operations = 0
        for i, (a, b) in enumerate(abstract_queries):
            if i % 40 == 0:
                j = 16 + (i // 40) % 32
                dest = (j + 23) % 64
                sparse.cut(anchors[j], leaves[j])
                full.set_edge(anchors[j], leaves[j], None)
                sparse.link(anchors[dest], leaves[j], 3)
                full.set_edge(anchors[dest], leaves[j], 3)
                operations += 2
            u, v = names[a], names[b]
            assert sparse.path_sum(u, v) == full.path_sum(u, v)
            operations += 1
            if i % 40 == 39:
                sparse.cut(anchors[dest], leaves[j])
                full.set_edge(anchors[dest], leaves[j], None)
                sparse.reset(anchors[j], leaves[j])
                full.set_edge(anchors[j], leaves[j], 1)
                operations += 2
        sparse.check_invariants()
        fingerprints.append(sparse.stats.as_dict())
        rows.append({"n": base.n, "subdivision_factor": spacing,
                     "public_operations": operations,
                     "live_size": sparse.size_report(),
                     "sparse": count_summary(sparse.stats, operations),
                     "full_lct": count_summary(full.stats, operations)})
    assert all(f == fingerprints[0] for f in fingerprints)
    return {"identical_sparse_primitive_counts": True, "rows": rows}


def arbitrary_endpoint_experiment(query_count=1600):
    rows = []
    for n in [255, 1023, 4095, 16383]:
        base = StaticTree(n, [(v, (v-1)//2, 1) for v in range(1, n)])
        sparse, full = DeviationForest(base), FullForest(base)
        rng = random.Random(535 + n)
        for child in rng.sample(range((n+1)//2, n), 16):
            parent = base.parent[child]
            sparse.reweight(parent, child, 2)
            full.set_edge(parent, child, 2)
        clear_stats(sparse.stats)
        clear_stats(full.stats)
        distinct_queries = set()
        for _ in range(query_count):
            u, v = rng.randrange(n), rng.randrange(n)
            distinct_queries.add(u)
            distinct_queries.add(v)
            assert sparse.path_sum(u, v) == full.path_sum(u, v)
        sparse.check_invariants()
        rows.append({"n": n, "k": sparse.k, "queries": query_count,
                     "distinct_query_vertices": len(distinct_queries),
                     "live_size": sparse.size_report(),
                     "sparse": count_summary(sparse.stats, query_count),
                     "full_lct": count_summary(full.stats, query_count)})
        # Returning to the baseline must erase all history from retained overlay.
        for u, v in list(sparse.deviations):
            sparse.reset(u, v)
        sparse.check_invariants()
        assert sparse.size_report()["virtual_vertices"] == 1
        rows[-1]["after_restore"] = sparse.size_report()
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = {"status": "PASS", "subdivision": subdivision_experiment(),
              "arbitrary_endpoints": arbitrary_endpoint_experiment(),
              "notes": ["Preprocessing and initial deviations are excluded from operation counters.",
                        "The full comparator uses the identical link-cut backend on all baseline nodes.",
                        "Primitive counts are not wall-clock timings or proofs of asymptotic bounds.",
                        "No pointwise dominance over adaptive full-size link-cut trees is claimed."]}
    text = json.dumps(result, indent=2)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
