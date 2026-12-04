"""Reproducible differential and invariant tests for DeviationForest.

Run: python test_deviation_forest.py --seeds 40 --steps 1000
The oracle stores every current edge and computes paths by a naive DFS.
No asymptotic claim is inferred from these tests.
"""

import argparse
import json
import random
import sys
import time
from pathlib import Path

from deviation_forest import CycleError, DeviationForest, StaticTree


class NaiveForest:
    def __init__(self, n, baseline):
        self.n = n
        self.edges = dict(baseline)

    def path_sum(self, source, target):
        graph = [[] for _ in range(self.n)]
        for (u, v), w in self.edges.items():
            graph[u].append((v, w))
            graph[v].append((u, w))
        seen = {source}
        stack = [(source, 0)]
        while stack:
            u, distance = stack.pop()
            if u == target:
                return distance
            for v, w in graph[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append((v, distance + w))
        return None

    def set_edge(self, u, v, weight):
        key = StaticTree.key(u, v)
        if key not in self.edges and weight is not None:
            if self.path_sum(u, v) is not None:
                raise CycleError()
        if weight is None:
            self.edges.pop(key, None)
        else:
            self.edges[key] = weight


def static_checks():
    rng = random.Random(314159)
    checks = 0
    for n in [1, 2, 7, 31, 80]:
        edges = [(v, rng.randrange(v), rng.randrange(-50, 51)) for v in range(1, n)]
        for root in set([0, n // 2, n - 1]):
            base = StaticTree(n, edges, root=root)
            oracle = NaiveForest(n, base.weights)
            for u in range(n):
                for v in range(n):
                    assert base.path_sum(u, v) == oracle.path_sum(u, v)
                    w = base.lca(u, v)
                    assert base.ancestor(w, u) and base.ancestor(w, v)
                    checks += 1
    return checks


def exposure_checks():
    """Every ordered pair on chain, star and branching baseline; clean collapse."""
    checks = 0
    for kind in ["chain", "star", "binary"]:
        n = 35
        edges = [(v, v-1 if kind == "chain" else 0 if kind == "star" else (v-1)//2,
                  (-1 if v % 2 else 1) * v) for v in range(1, n)]
        base = StaticTree(n, edges)
        df = DeviationForest(base)
        for u in range(n):
            for v in range(n):
                assert df.path_sum(u, v) == base.path_sum(u, v)
                assert df.connected(u, v)
                assert df.size_report()["virtual_vertices"] == 1
                df.check_invariants()
                checks += 1
        # Make every baseline edge exceptional, then clear in shuffled order.
        rng = random.Random(2718)
        order = list(base.weights)
        rng.shuffle(order)
        for u, v in order:
            df.reweight(u, v, base.weights[(u, v)] + 1000)
            df.check_invariants()
        rng.shuffle(order)
        for u, v in order:
            df.reset(u, v)
            df.check_invariants()
        assert df.k == 0 and df.size_report()["virtual_vertices"] == 1
    return checks


def adversarial_checks():
    """Shared endpoints, cycle failures, zero/negative sums, repeated restoration."""
    base = StaticTree(9, [(0, 1, 0), (1, 2, -3), (2, 3, 3), (3, 4, 0),
                         (4, 5, 1), (5, 6, -1), (6, 7, 4), (7, 8, -4)])
    df, oracle = DeviationForest(base), NaiveForest(base.n, base.weights)
    operations = [(2, 3, None), (5, 6, None), (0, 8, 0), (1, 4, 9),
                  (0, 8, -7), (1, 4, None), (2, 3, 3), (0, 8, None), (5, 6, -1)]
    checks, rejections = 0, 0
    for repeat in range(50):
        for u, v, w in operations:
            expect_failure = False
            try:
                oracle.set_edge(u, v, w)
            except CycleError:
                expect_failure = True
            before = dict(df.deviations)
            try:
                df.set_edge(u, v, w)
                assert not expect_failure
            except CycleError:
                assert expect_failure and df.deviations == before
                rejections += 1
            df.check_invariants()
            for a in range(9):
                for b in range(9):
                    assert df.path_sum(a, b) == oracle.path_sum(a, b)
                    checks += 1
        assert df.k == 0
    # Attempt a cycle at the baseline and make sure all transient marks vanish.
    try:
        df.link(0, 8, 42)
        raise AssertionError("cycle accepted")
    except CycleError:
        rejections += 1
    df.check_invariants()
    assert df.size_report()["virtual_vertices"] == 1
    return checks, rejections


def random_checks(seeds, steps):
    checks = updates = rejections = 0
    max_k = max_virtual = 0
    totals = {}
    for seed in range(seeds):
        rng = random.Random(seed + 20261203)
        n = rng.randrange(2, 65)
        edges = [(v, rng.randrange(v), rng.randrange(-20, 21)) for v in range(1, n)]
        base = StaticTree(n, edges, root=rng.randrange(n))
        df, oracle = DeviationForest(base), NaiveForest(n, base.weights)
        for step in range(steps):
            if rng.random() < 0.67:
                mode = rng.randrange(5)
                if mode == 0 and oracle.edges:
                    u, v = rng.choice(list(oracle.edges))
                    weight = None
                elif mode == 1 and df.deviations:
                    u, v = rng.choice(list(df.deviations))
                    weight = base.weights.get((u, v))
                elif mode == 2 and oracle.edges:
                    u, v = rng.choice(list(oracle.edges))
                    weight = rng.randrange(-30, 31)
                else:
                    u, v = rng.sample(range(n), 2)
                    weight = rng.randrange(-30, 31)
                before = dict(df.deviations)
                expected_failure = False
                try:
                    oracle.set_edge(u, v, weight)
                except CycleError:
                    expected_failure = True
                try:
                    df.set_edge(u, v, weight)
                    assert not expected_failure, (seed, step, "missed cycle")
                    updates += 1
                except CycleError:
                    assert expected_failure and df.deviations == before
                    rejections += 1
                df.check_invariants()
                expected_deviations = {key: oracle.edges.get(key)
                    for key in set(base.weights) | set(oracle.edges)
                    if base.weights.get(key) != oracle.edges.get(key)}
                assert df.deviations == expected_deviations
            for _ in range(3):
                u, v = rng.randrange(n), rng.randrange(n)
                got, expected = df.path_sum(u, v), oracle.path_sum(u, v)
                assert got == expected, (seed, step, u, v, got, expected)
                assert df.connected(u, v) == (expected is not None)
                checks += 1
            df.check_invariants()
            max_k = max(max_k, df.k)
            max_virtual = max(max_virtual, df.size_report()["virtual_vertices"])
        for key, count in df.stats.as_dict().items():
            totals[key] = totals.get(key, 0) + count
    return {"random_path_and_connectivity_pairs": checks,
            "successful_random_updates": updates,
            "rejected_random_cycles": rejections,
            "maximum_live_deviations": max_k,
            "maximum_virtual_vertices": max_virtual,
            "primitive_counts": totals}


def clone_checks():
    rng = random.Random(20261204)
    n = 63
    base = StaticTree(n, [(v, (v-1)//2, v) for v in range(1, n)])
    parent = DeviationForest(base)
    parent_oracle = NaiveForest(n, base.weights)
    for u, v in list(base.weights)[::3]:
        parent.reweight(u, v, -v)
        parent_oracle.set_edge(u, v, -v)
    children = [parent.clone() for _ in range(12)]
    child_oracles = []
    checks = 0
    for child in children:
        assert child.base is base
        assert not ({id(v.node) for v in child._vertices.values()} &
                    {id(v.node) for v in parent._vertices.values()})
        oracle = NaiveForest(n, parent_oracle.edges)
        for _ in range(100):
            u, v = rng.choice(list(base.weights))
            weight = None if rng.random() < 0.4 else rng.randrange(-100, 101)
            child.set_edge(u, v, weight)
            oracle.set_edge(u, v, weight)
        child.check_invariants()
        child_oracles.append(oracle)
    for structure, oracle in [(parent, parent_oracle)] + list(zip(children, child_oracles)):
        for _ in range(300):
            u, v = rng.randrange(n), rng.randrange(n)
            assert structure.path_sum(u, v) == oracle.path_sum(u, v)
            checks += 1
        structure.check_invariants()
    return checks


def highwater_compaction_checks():
    """Growing and shrinking a large star must release hash-table capacity."""
    n = 4097
    base = StaticTree(n, [(0, v, 1) for v in range(1, n)])
    df = DeviationForest(base)
    maps = ["_vertices", "_base_edges", "_extra_edges", "deviations"]
    for v in range(1, n):
        df.reweight(0, v, 2)
    assert df._vertices[0].child_count == n - 1
    peak_bytes = sum(sys.getsizeof(getattr(df, name)) for name in maps)
    order = list(range(1, n))
    random.Random(47).shuffle(order)
    for v in order:
        df.reset(0, v)
    df.check_invariants()
    retained_bytes = sum(sys.getsizeof(getattr(df, name)) for name in maps)
    assert df.k == 0 and df._vertices[0].child_count == 0
    assert retained_bytes < 4096
    return {"peak_deviations": n - 1, "peak_dictionary_bytes": peak_bytes,
            "restored_dictionary_bytes": retained_bytes,
            "dictionary_compactions": df.stats.dictionary_compactions,
            "note": "sys.getsizeof reports dictionary containers, not total process memory."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seeds", type=int, default=40)
    parser.add_argument("--steps", type=int, default=1000)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    started = time.perf_counter()
    result = {"static_path_checks": static_checks(),
              "clean_exposure_pairs": exposure_checks(),
              "independent_clone_path_checks": clone_checks(),
              "highwater_compaction": highwater_compaction_checks()}
    adversarial, rejected = adversarial_checks()
    result.update({"adversarial_path_checks": adversarial,
                   "adversarial_cycle_rejections": rejected})
    result.update(random_checks(args.seeds, args.steps))
    result.update({"status": "PASS", "seeds": args.seeds, "steps_per_seed": args.steps,
                   "elapsed_seconds": round(time.perf_counter() - started, 3),
                   "notes": "Exact differential tests; not a proof of asymptotic bounds."})
    rendered = json.dumps(result, indent=2)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered + "\n")
    print(rendered)


if __name__ == "__main__":
    main()
