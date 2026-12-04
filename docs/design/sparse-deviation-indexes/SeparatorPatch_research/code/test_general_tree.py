"""Independent differential and regression checks for the general-tree reduction."""

import math
import random
import unittest

from algebra import INF, glue, make_summary
from general_tree import Edge, TreeIndex
from persistent_avl import PersistentMap


def original_floyd(index, version):
    """Oracle on ORIGINAL vertices; no port expansion or summary code is used."""
    vertices = index.vertices
    positions = {v: i for i, v in enumerate(vertices)}
    n = len(vertices)
    d = [[math.inf for _ in vertices] for _ in vertices]
    for i in range(n):
        d[i][i] = 0
    weights = dict(version.overrides.items())
    for edge_id, edge in enumerate(index.edges):
        a, b = positions[edge.tail], positions[edge.head]
        d[a][b] = min(d[a][b], weights.get(edge_id, edge.weight))
    for intermediate in range(n):
        for source in range(n):
            for target in range(n):
                d[source][target] = min(d[source][target],
                                        d[source][intermediate] + d[intermediate][target])
    return positions, d


def random_fixture(rng, nbags=12, width=4):
    """Generate a valid degree-three decomposition with connected occurrences."""
    bags = [tuple(range(width))]
    next_vertex = width
    degree = [0]
    tree_edges = []
    for u in range(1, nbags):
        available = [v for v in range(u) if degree[v] < 3]
        parent = rng.choice(available)
        degree[parent] += 1
        degree.append(1)
        tree_edges.append((parent, u))
        keep_count = rng.randrange(min(width, len(bags[parent])) + 1)
        kept = rng.sample(bags[parent], keep_count)
        fresh_count = rng.randrange(width - keep_count + 1)
        if keep_count + fresh_count == 0:
            fresh_count = 1
        fresh = list(range(next_vertex, next_vertex + fresh_count))
        next_vertex += fresh_count
        bags.append(tuple(kept + fresh))
    arcs = []
    represented = set()
    for u, bag in enumerate(bags):
        for a in bag:
            for b in bag:
                if (a, b) not in represented and rng.random() < 0.36:
                    represented.add((a, b))
                    weight = INF if rng.random() < 0.08 else rng.randrange(12)
                    arcs.append(Edge(a, b, weight, u))
    if not arcs:
        arcs.append(Edge(bags[0][0], bags[0][0], 0, 0))
    return TreeIndex(bags, tree_edges, arcs)


class AlgebraTests(unittest.TestCase):
    def test_repeated_separator_crossing(self):
        # A single rectangular cross-product misses this four-crossing walk.
        left = make_summary(("L", "M1", "M2", "M3"),
                            (("L", "M1", 0), ("M2", "M3", 0)))
        right = make_summary(("M1", "M2", "M3", "R"),
                             (("M1", "M2", 0), ("M3", "R", 0)))
        naive = min(left.distance("L", m) + right.distance(m, "R")
                    for m in ("M1", "M2", "M3"))
        self.assertEqual(naive, INF)
        self.assertEqual(glue((left, right), ("L", "R")).distance("L", "R"), 0)
        index = TreeIndex(((0, 1, 2, 3), (1, 2, 3, 4)), ((0, 1),),
                          (Edge(0, 1, 0, 0), Edge(2, 3, 0, 0),
                           Edge(1, 2, 0, 1), Edge(3, 4, 0, 1)))
        self.assertEqual(index.baseline.distance(0, 4), 0)

    def test_elimination_associativity(self):
        rng = random.Random(889)
        for _ in range(60):
            pieces = []
            all_arcs = []
            for labels in ((0, 1, 2), (1, 2, 3), (2, 3, 4)):
                arcs = [(a, b, rng.randrange(8)) for a in labels for b in labels
                        if rng.random() < 0.4]
                pieces.append(make_summary(labels, arcs))
                all_arcs.extend(arcs)
            full = make_summary(range(5), all_arcs)
            first = glue(pieces[:2], (0, 2, 3))
            reduced = glue((first, pieces[2]), (0, 4))
            self.assertEqual(reduced.distance(0, 4), full.distance(0, 4))
            self.assertEqual(reduced.distance(4, 0), full.distance(4, 0))


class PersistentMapTests(unittest.TestCase):
    def test_arbitrary_branching_against_dict(self):
        rng = random.Random(271828)
        versions = [(PersistentMap(), {})]
        for _ in range(1200):
            parent, model = rng.choice(versions)
            expected = dict(model)
            key = rng.randrange(80)
            if rng.random() < 0.4:
                child = parent.delete(key)
                expected.pop(key, None)
            else:
                value = rng.randrange(1000)
                child = parent.set(key, value)
                expected[key] = value
            child.validate()
            self.assertEqual(dict(child.items()), expected)
            self.assertEqual(len(child), len(expected))
            self.assertEqual(dict(parent.items()), model)
            versions.append((child, expected))


class GeneralTreeTests(unittest.TestCase):
    def test_clean_side_branch_inside_corridor(self):
        index = TreeIndex(((0, 1), (0, 1, 2), (2, 3), (0, 1, 4)),
                          ((0, 1), (1, 2), (1, 3)),
                          (Edge(0, 4, 1, 3), Edge(4, 1, 1, 3),
                           Edge(1, 2, 1, 1), Edge(2, 3, 1, 2)))
        baseline = index.baseline
        result = baseline.query(0, 3)
        self.assertEqual(result.distance, 4)
        self.assertEqual(result.virtual_nodes, (0, 2))
        # Endpoint local arcs must be excluded from the cached corridor.
        self.assertEqual(index.corridors[0, 2].distance((0, 0), (2, 2)), 3)
        self.assertEqual(index.corridors[0, 2].distance((0, 0), (2, 3)), INF)
        self.assertEqual(baseline.set_edge(2, 10).distance(0, 3), 13)
        changed_side = baseline.set_edge(0, 5)
        self.assertEqual(changed_side.distance(0, 3), 8)
        self.assertIn(1, changed_side.query(0, 3).virtual_nodes)
        self.assertEqual(baseline.distance(0, 3), 4)

    def test_component_summary_does_not_use_outside_dirty_arc(self):
        index = TreeIndex(((0, 1), (0, 1, 2)), ((0, 1),),
                          (Edge(0, 1, 1, 0), Edge(1, 2, 0, 1), Edge(2, 1, 0, 1)))
        self.assertEqual(index.directional[1, 0].distance((1, 0), (1, 1)), INF)
        self.assertEqual(index.baseline.set_edge(0, 100).distance(0, 1), 100)
        self.assertEqual(index.baseline.set_edge(0, INF).distance(0, 1), INF)

    def test_zero_cycles_disconnected_infinity_and_large_integers(self):
        huge = 2 ** 160 + 17
        index = TreeIndex(((0, 1), (1, 2), (3, 4)), ((0, 1), (1, 2)),
                          (Edge(0, 1, 0, 0), Edge(1, 0, 0, 0),
                           Edge(1, 2, huge, 1), Edge(3, 4, INF, 2)))
        version = index.baseline
        self.assertEqual(version.distance(0, 2), huge)
        self.assertEqual(version.distance(2, 0), INF)
        self.assertEqual(version.distance(0, 3), INF)
        self.assertEqual(version.distance(4, 4), 0)
        child = version.set_edge(3, 0)
        self.assertEqual(child.distance(3, 4), 0)
        self.assertEqual(child.k, 1)
        self.assertEqual(child.restore(3).k, 0)
        self.assertEqual(version.distance(3, 4), INF)

    def test_terminal_pins_and_port_expansion(self):
        index = TreeIndex(((0, 1), (1, 2), (1, 3)), ((0, 1), (1, 2)),
                          (Edge(0, 1, 2, 0), Edge(1, 2, 3, 1),
                           Edge(2, 1, 1, 1), Edge(1, 3, 4, 2)))
        before = len(index.corridors)
        result = index.baseline.query(2, 3)
        self.assertEqual(result.distance, 5)
        self.assertIn(index.anchor[2], result.virtual_nodes)
        self.assertIn(index.anchor[3], result.virtual_nodes)
        self.assertEqual(index.baseline.k, 0)
        self.assertEqual(len(index.corridors), before)
        labels, arcs = index.expanded_graph()
        expanded = make_summary(labels, arcs)
        expected_positions, expected = original_floyd(index, index.baseline)
        for source in index.vertices:
            for target in index.vertices:
                for source_bag in index.occurrences[source]:
                    for target_bag in index.occurrences[target]:
                        self.assertEqual(expanded.distance((source_bag, source), (target_bag, target)),
                                         expected[expected_positions[source]][expected_positions[target]])

    def test_rerooting_single_bag_parallel_arcs_and_restoration(self):
        bags = ((0, 1), (1, 2), (1, 3))
        tree_edges = ((0, 1), (1, 2))
        edges = (Edge(0, 1, 7, 0), Edge(0, 1, 3, 0),
                 Edge(1, 2, 2, 1), Edge(2, 1, 0, 1), Edge(1, 3, 4, 2))
        for root in range(3):
            index = TreeIndex(bags, tree_edges, edges, root=root)
            changed = index.baseline.set_edge(1, INF).set_edge(0, 11)
            positions, expected = original_floyd(index, changed)
            for source in index.vertices:
                for target in index.vertices:
                    self.assertEqual(changed.distance(source, target),
                                     expected[positions[source]][positions[target]])
            restored = changed.restore(0).restore(1)
            self.assertEqual(restored.k, 0)
            self.assertEqual(restored.distance(0, 3), 7)
        single = TreeIndex(((0, 1, 2),), (), (Edge(0, 1, 0, 0), Edge(1, 2, 3, 0)))
        self.assertEqual(single.baseline.distance(0, 2), 3)
        self.assertEqual(single.baseline.set_edge(1, INF).distance(0, 2), INF)
        self.assertEqual(single.baseline.query(0, 2).virtual_nodes, (0,))

    def test_virtual_tree_and_exact_sparse_reduction_under_branching(self):
        rng = random.Random(20261203)
        query_count = 0
        for _ in range(22):
            index = random_fixture(rng, rng.randrange(2, 15), rng.randrange(2, 5))
            versions = [index.baseline]
            models = [{}]
            for edit in range(42):
                parent_number = rng.randrange(len(versions))
                parent = versions[parent_number]
                edge_id = rng.randrange(len(index.edges))
                weight = rng.choice((0, rng.randrange(25), INF, index.edges[edge_id].weight))
                child = parent.set_edge(edge_id, weight)
                model = dict(models[parent_number])
                if weight == index.edges[edge_id].weight:
                    model.pop(edge_id, None)
                else:
                    model[edge_id] = weight
                self.assertEqual(dict(child.overrides.items()), model)
                self.assertEqual(dict(parent.overrides.items()), models[parent_number])
                child.overrides.validate()
                versions.append(child)
                models.append(model)
                positions, expected = original_floyd(index, child)
                for _ in range(5):
                    source, target = rng.choices(index.vertices, k=2)
                    result = child.query(source, target)
                    self.assertEqual(result.distance, expected[positions[source]][positions[target]],
                                     (index.bags, index.edges, model, source, target))
                    self.assertLessEqual(len(result.virtual_nodes), 2 * (child.k + 3) - 1)
                    self.assertLessEqual(result.stats.max_boundary, 2 * index.b + 2)
                    query_count += 1
                if edit % 10 == 0:
                    # Recheck an old branch after unrelated descendants were created.
                    old = rng.choice(versions)
                    source, target = rng.choices(index.vertices, k=2)
                    old_positions, old_expected = original_floyd(index, old)
                    self.assertEqual(old.distance(source, target),
                                     old_expected[old_positions[source]][old_positions[target]])
        self.assertEqual(query_count, 4620)

    def test_validation_rejects_invalid_input(self):
        for weight in (-1, -math.inf, math.nan, 1.5, True):
            with self.assertRaises(ValueError):
                TreeIndex(((0, 1),), (), ((0, 1, weight),))
        index = TreeIndex(((0, 1),), (), ((0, 1, 2),))
        with self.assertRaises(ValueError):
            index.baseline.set_edge(0, -1)
        with self.assertRaises(IndexError):
            index.baseline.set_edge(8, 1)
        with self.assertRaises(KeyError):
            index.baseline.distance(0, 99)
        with self.assertRaises(ValueError):
            TreeIndex(((0,), (1,), (0,)), ((0, 1), (1, 2)), ())
        with self.assertRaises(ValueError):
            TreeIndex(((0,), (1,)), ((0, 1),), ((0, 1, 1),))
        with self.assertRaises(ValueError):
            TreeIndex(((0,), (0,), (0,), (0,), (0,)),
                      ((0, 1), (0, 2), (0, 3), (0, 4)), ())
        other = TreeIndex(((0, 1),), (), ((0, 1, 2),))
        with self.assertRaises(ValueError):
            index.query(other.baseline, 0, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
