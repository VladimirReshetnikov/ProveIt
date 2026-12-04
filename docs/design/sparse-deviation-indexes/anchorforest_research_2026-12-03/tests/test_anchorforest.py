"""Independent exact tests for the persistent AnchorForest reference.

Run from the package directory: python3 -m unittest discover -s tests -v
The full-graph oracle deliberately knows nothing about the virtual-tree code.
"""

from __future__ import annotations

import random
import sys
import unittest
from collections import deque
from dataclasses import FrozenInstanceError
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"src"))
from anchorforest import BaseTree, CycleError


def pair(u, v):
    return min(u, v), max(u, v)


def oracle_path(n, edges, start, target):
    if start == target:
        return 0, []
    adj = [[] for _ in range(n)]
    for (u, v), w in edges.items():
        adj[u].append((v, w)); adj[v].append((u, w))
    q = deque([start]); previous = {start: None}
    while q:
        u = q.popleft()
        for v, w in adj[u]:
            if v not in previous:
                previous[v] = (u, w)
                q.append(v)
    if target not in previous:
        return None, None
    result = []; total = 0; v = target
    while v != start:
        u, w = previous[v]
        result.append((u, v, w)); total += w; v = u
    return total, list(reversed(result))


def oracle_update(n, edges, u, v, weight):
    old = edges.get(pair(u, v))
    if u == v:
        if weight is None:
            return dict(edges)
        raise CycleError()
    if old is None and weight is not None and oracle_path(n, edges, u, v)[0] is not None:
        raise CycleError()
    result = dict(edges)
    if weight is None:
        result.pop(pair(u, v), None)
    else:
        result[pair(u, v)] = weight
    return result


class AnchorForestTests(unittest.TestCase):
    def check_version(self, version, expected, all_pairs=False, rng=None):
        n = version.base.n
        self.assertEqual(dict(((u, v), w) for u, v, w in version.logical_edges()), expected)
        base_edges = {pair(v, version.base.parent[v]): version.base.parent_weight[v]
                      for v in range(n) if version.base.parent[v] >= 0}
        keys = set(expected)|set(base_edges)
        self.assertEqual(version.k, sum(expected.get(e) != base_edges.get(e) for e in keys))
        self.assertEqual(version.total_weight, sum(expected.values()))
        self.assertEqual(version.component_count, n-len(expected))
        version.assert_invariants()
        probes = [(u, v) for u in range(n) for v in range(n)] if all_pairs else [
            (rng.randrange(n), rng.randrange(n)) for _ in range(6)]
        old_state = (version._virtual, version._marks, version._overrides, version._added)
        for u, v in probes:
            total, path = oracle_path(n, expected, u, v)
            self.assertEqual(version.path_sum(u, v), total)
            result = version.query(u, v, expand=True)
            self.assertEqual(result.total, total)
            actual = None if result.edges is None else [(e.u, e.v, e.weight) for e in result.edges]
            self.assertEqual(actual, path)
            self.assertLessEqual(result.stats.skeleton_vertices, 4*version.k+5)
            self.assertLessEqual(result.stats.virtual_vertices_added, 4)
            self.assertLessEqual(result.stats.virtual_edges_added, 6)
        self.assertEqual(old_state, (version._virtual, version._marks, version._overrides, version._added))

    def test_baseline_lca_all_pairs(self):
        rng = random.Random(21941)
        for n in (1, 2, 8, 31, 67):
            edges = [(rng.randrange(v), v, rng.randrange(-20, 21)) for v in range(1, n)]
            for root in {0, n-1}:
                base = BaseTree(n, edges, root=root)
                expected = {pair(u, v): w for u, v, w in edges}
                self.check_version(base.initial(), expected, all_pairs=True)
                for u in range(n):
                    ancestors = set(); x = u
                    while x >= 0:
                        ancestors.add(x); x = base.parent[x]
                    for v in range(n):
                        x = v
                        while x not in ancestors:
                            x = base.parent[x]
                        self.assertEqual(base.lca(u, v), x)

    def test_exhaustive_depth_two_branching(self):
        # Every assignment/deletion of every unordered edge, from every
        # one-edit version of every rooted four-site tree shape below.
        shapes = [[(0, 1, 1), (1, 2, -2), (2, 3, 0)],
                  [(0, 1, 1), (0, 2, -2), (0, 3, 0)],
                  [(0, 1, 1), (1, 2, -2), (1, 3, 0)]]
        choices = [(u, v, w) for u in range(4) for v in range(u+1, 4)
                   for w in (None, -2, 0, 1, 5)]
        checked = 0
        for edges in shapes:
            base = BaseTree(4, edges)
            initial = base.initial(); oracle = {pair(u, v): w for u, v, w in edges}
            first = [(initial, oracle)]
            for u, v, w in choices:
                try:
                    expected = oracle_update(4, oracle, u, v, w)
                except CycleError:
                    with self.assertRaises(CycleError): initial.set_edge(u, v, w)
                else:
                    first.append((initial.set_edge(u, v, w), expected))
            for old, old_oracle in first:
                for u, v, w in choices:
                    try:
                        expected = oracle_update(4, old_oracle, u, v, w)
                    except CycleError:
                        with self.assertRaises(CycleError): old.set_edge(u, v, w)
                    else:
                        new = old.set_edge(u, v, w)
                        self.check_version(new, expected, all_pairs=True)
                        checked += 1
                self.check_version(old, old_oracle, all_pairs=True)
            self.check_version(initial, oracle, all_pairs=True)
        self.assertEqual(checked, 1102)

    def test_dense_support_and_random_restores(self):
        rng = random.Random(81827)
        n = 257
        edges = [(rng.randrange(v), v, rng.randrange(-4, 5)) for v in range(1, n)]
        base = BaseTree(n, edges, root=173)
        original = {pair(u, v): w for u, v, w in edges}
        current, oracle = base.initial(), dict(original)
        retained = [(current, dict(oracle))]
        order = list(edges); rng.shuffle(order)
        for step, (u, v, w) in enumerate(order):
            current = current.set_edge(u, v, w+100)
            oracle[pair(u, v)] = w+100
            if step % 19 == 0:
                retained.append((current, dict(oracle)))
            self.check_version(current, oracle, rng=rng)
        self.assertEqual(current.k, n-1)
        rng.shuffle(order)
        for u, v, w in order:
            current = current.set_edge(u, v, w)
            oracle[pair(u, v)] = w
            self.check_version(current, oracle, rng=rng)
        self.assertEqual(current.k, 0)
        for old, expected in retained:
            self.check_version(old, expected, rng=rng)

    def test_random_branching_and_reversions(self):
        rng = random.Random(20261203)
        for n in (2, 7, 25, 91):
            edges = [(rng.randrange(v), v, rng.randrange(-9, 10)) for v in range(1, n)]
            base = BaseTree(n, edges, root=rng.randrange(n))
            initial = {pair(u, v): w for u, v, w in edges}
            pool = [(base.initial(), initial)]
            for step in range(900):
                old, expected_old = rng.choice(pool)
                if rng.random() < .60:
                    u, v, base_weight = rng.choice(edges)
                    weight = rng.choice((None, base_weight, rng.randrange(-25, 26)))
                else:
                    u, v = rng.sample(range(n), 2)
                    weight = None if rng.random() < .40 else rng.randrange(-25, 26)
                try:
                    expected = oracle_update(n, expected_old, u, v, weight)
                except CycleError:
                    with self.assertRaises(CycleError): old.set_edge(u, v, weight)
                else:
                    new = old.set_edge(u, v, weight)
                    self.check_version(new, expected, rng=rng)
                    # Counters include at most two query marks for cycle checks
                    # and two persistent support marks for the logical edit.
                    self.assertLessEqual(new.last_update.virtual_vertices_added, 8)
                    self.assertLessEqual(new.last_update.virtual_vertices_removed, 4)
                    self.assertLessEqual(new.last_update.virtual_edges_added, 12)
                    self.assertLessEqual(new.last_update.virtual_edges_removed, 6)
                    pool.append((new, expected))
                    if len(pool) > 70:
                        del pool[rng.randrange(1, len(pool))]
                self.check_version(old, expected_old, rng=rng)
            for old, expected in pool:
                self.check_version(old, expected, rng=rng)
                restored = old
                for e in sorted(set(expected)-set(initial)):
                    restored = restored.set_edge(*e, None)
                for e, value in sorted(initial.items()):
                    restored = restored.set_edge(*e, value)
                self.assertEqual(restored.k, 0)
                self.assertEqual(restored.virtual_size, 1)
                self.assertEqual(restored.terminal_size, 1)
                self.check_version(restored, initial, rng=rng)

    def test_repeated_branch_from_ancestor_and_nonbase_relabel(self):
        base = BaseTree(7, [(0, 1, 4), (0, 2, 7), (1, 3, -8),
                            (1, 4, 0), (2, 5, 1), (2, 6, 3)])
        v0 = base.initial(); cut = v0.set_edge(0, 1, None)
        for weight in range(-100, 101):
            leaf = cut.set_edge(3, 6, weight)
            self.assertEqual(leaf.path_sum(4, 5), 0+(-8)+weight+3+1)
            self.assertEqual(leaf.component_count, 1)
            self.assertEqual(leaf.set_edge(3, 6, weight+1).k, 2)
            restored = leaf.set_edge(3, 6, None).set_edge(0, 1, 4)
            self.assertEqual(restored.k, 0)
            self.assertEqual(v0.path_sum(4, 5), 12)
            self.assertIsNone(cut.path_sum(4, 5))
            leaf.assert_invariants()

    def test_single_site_and_invalid_inputs(self):
        v = BaseTree(1, []).initial()
        self.assertEqual(v.path_sum(0, 0), 0)
        self.assertEqual(v.path_edges(0, 0), ())
        self.assertIs(v, v.fork())
        self.assertIs(v, v.set_edge(0, 0, None))
        with self.assertRaises(CycleError): v.set_edge(0, 0, 3)
        with self.assertRaises(ValueError): v.path_sum(0, 1)
        with self.assertRaises(FrozenInstanceError): v.total_weight = 8
        with self.assertRaises(FrozenInstanceError): v.base.root = 4
        with self.assertRaises(ValueError): BaseTree(3, [(0, 1, 1), (0, 1, 2)])
        with self.assertRaises(ValueError): BaseTree(4, [(0, 1, 1), (1, 2, 2), (2, 0, 3)])
        with self.assertRaises(TypeError): BaseTree(2, [(0, 1, 0.5)])
        with self.assertRaises(TypeError): BaseTree(2, [(0, 1, 2)]).initial().set_edge(0, 1, 1.5)


if __name__ == "__main__":
    unittest.main()
