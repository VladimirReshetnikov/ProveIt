"""Independent exact tests for the fast path-decomposition specialization."""

import random
import unittest

from algebra import INF, closure
from path_index import Arc, PathIndex, PathStats


def brute_distances(index, weights):
    matrix = [[INF] * index.nvertices for _ in range(index.nvertices)]
    for arc, weight in zip(index.arcs, weights):
        matrix[arc.tail][arc.head] = min(matrix[arc.tail][arc.head], weight)
    return closure(matrix)


class PathIndexTests(unittest.TestCase):
    def assert_snapshot(self, index, version, weights):
        self.assertEqual(index.materialize_weights(version), tuple(weights))
        self.assertEqual(version.deviations,
                         sum(x != arc.weight for x, arc in zip(weights, index.arcs)))
        index.check_invariants(version)
        expected = brute_distances(index, weights)
        for source in range(index.nvertices):
            for target in range(index.nvertices):
                self.assertEqual(index.distance(version, source, target),
                                 expected[source][target],
                                 (index.bags, weights, source, target))

    def test_single_bag_and_infinity(self):
        index = PathIndex([(2, 0, 1)], [Arc(0, 1, 0, 5), Arc(1, 2, 0, 0),
                                         Arc(2, 0, 0, INF), Arc(0, 0, 0, 7)])
        self.assert_snapshot(index, index.empty, [5, 0, INF, 7])
        edited = index.set_weight(index.empty, 2, 1)
        self.assert_snapshot(index, edited, [5, 0, 1, 7])
        loop = index.set_weight(edited, 3, 0)
        self.assert_snapshot(index, loop, [5, 0, 1, 0])
        restored = index.restore(index.restore(loop, 3), 2)
        self.assertIsNone(restored.root)
        self.assert_snapshot(index, index.empty, [5, 0, INF, 7])

    def test_no_edges_disconnected_and_varying_bags(self):
        index = PathIndex([(0,), (1,), (2,)], [])
        self.assert_snapshot(index, index.empty, [])
        varying = PathIndex([(0, 1), (1, 2, 3), (3, 2), (3,)],
                            [(0, 1, 0, 2), (1, 2, 1, 0), (2, 3, 2, 4)])
        self.assert_snapshot(varying, varying.empty, [2, 0, 4])

    def test_excursions_and_both_directions(self):
        bags = [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5)]
        arcs = [(4, 2, 2, 1), (2, 1, 0, 1), (1, 3, 1, 1),
                (3, 5, 3, 1), (5, 4, 3, 1), (4, 5, 3, 20),
                (3, 4, 2, 10), (0, 2, 0, 0), (2, 0, 0, 0)]
        index = PathIndex(bags, arcs)
        self.assert_snapshot(index, index.empty, [arc[3] for arc in arcs])
        self.assertEqual(index.distance(index.empty, 4, 5), 4)
        self.assertEqual(index.distance(index.empty, 3, 4), 2)
        removed = index.set_weight(index.empty, 1, INF)
        self.assert_snapshot(index, removed, [1, INF, 1, 1, 1, 20, 10, 0, 0])
        self.assertEqual(index.distance(removed, 4, 5), 20)

    def test_random_branching_updates_and_restorations(self):
        rng = random.Random(8134407)
        total_states = 0
        for trial in range(18):
            n = rng.randrange(3, 11)
            b = rng.randrange(2, min(n, 4) + 1)
            bags = [list(range(i, i + b)) for i in range(n - b + 1)]
            for bag in bags:
                rng.shuffle(bag)
            arcs = []
            for u in range(n):
                for v in range(n):
                    eligible = [i for i, bag in enumerate(bags) if u in bag and v in bag]
                    if u != v and eligible and rng.random() < 0.47:
                        arcs.append(Arc(u, v, rng.choice(eligible), rng.choice([0, 1, 3, 8, INF])))
            if not arcs:
                arcs = [Arc(0, 1, 0, 1)]
            index = PathIndex(bags, arcs)
            baseline = tuple(arc.weight for arc in arcs)
            versions = [(index.empty, baseline)]
            self.assert_snapshot(index, index.empty, baseline)
            total_states += 1
            for step in range(34):
                parent, values = rng.choice(versions)
                eid = rng.randrange(len(arcs))
                weight = arcs[eid].weight if rng.random() < 0.30 else rng.choice([0, 2, 5, 13, INF])
                values = list(values)
                values[eid] = weight
                new = index.set_weight(parent, eid, weight)
                self.assert_snapshot(index, new, values)
                versions.append((new, tuple(values)))
                # Keep testing a historical snapshot after further branches.
                old, old_values = rng.choice(versions)
                self.assert_snapshot(index, old, old_values)
                total_states += 2
            chosen, _ = versions[-1]
            for eid in range(len(arcs)):
                chosen = index.restore(chosen, eid)
            self.assertIsNone(chosen.root)
            self.assert_snapshot(index, chosen, baseline)
            total_states += 1
        self.assertEqual(total_states, 1260)

    def test_gap_products_against_direct_fold(self):
        rng = random.Random(927211)
        bags = [(i, i + 1, i + 2) for i in range(11)]
        arcs = [Arc(i, i + 1, min(i, 10), 1) for i in range(12)]
        arcs += [Arc(i + 1, i, min(i, 10), 2) for i in range(12)]
        index = PathIndex(bags, arcs)
        version = index.empty
        for eid in rng.sample(range(len(arcs)), 10):
            version = index.set_weight(version, eid, rng.choice([0, 5, INF]))
        all_weights = index.materialize_weights(version)
        leaves = [index._make_leaf(i, tuple(all_weights[eid] for eid in index._owned[i]), None)
                  for i in range(index.nbags)]
        for lo in range(index.nbags + 1):
            product = index._identity
            for stop in range(lo, index.nbags + 1):
                if stop > lo:
                    product = index._compose(product, leaves[stop - 1], None)
                self.assertEqual(index.range_product(version, lo, stop), product)

    def test_rotation_and_removal_stress(self):
        rng = random.Random(71422)
        bags = [(i, i + 1) for i in range(65)]
        arcs = [Arc(i, i + 1, i, 1) for i in range(65)]
        index = PathIndex(bags, arcs)
        version = index.empty
        for eid in range(65):
            version = index.set_weight(version, eid, 2)
            index.check_invariants(version)
        full = version
        self.assertEqual(index.distance(full, 0, 65), 130)
        order = list(range(65))
        rng.shuffle(order)
        for remaining, eid in enumerate(order):
            version = index.restore(version, eid)
            index.check_invariants(version)
            self.assertEqual(index.distance(version, 0, 65), 129 - remaining)
        self.assertIsNone(version.root)
        self.assertEqual(index.distance(full, 0, 65), 130)

    def test_repeated_bags_and_arbitrary_owners(self):
        # The same vertex set has different port orders in adjacent bags.
        # Some arcs are owned only at a later occurrence, and bag dimensions
        # shrink and expand while every vertex's occurrence interval stays
        # contiguous. This exercises typed identity/gap handling together.
        bags = [(0, 1), (1, 0, 2), (2, 1, 0), (1, 2),
                (2, 1, 3), (3, 2, 1), (2, 3), (3,)]
        arcs = [Arc(0, 1, 2, 6), Arc(1, 0, 0, 0), Arc(0, 2, 1, 4),
                Arc(2, 0, 2, INF), Arc(1, 2, 3, 8), Arc(2, 1, 5, 2),
                Arc(1, 3, 5, 1), Arc(3, 1, 4, 9), Arc(2, 3, 6, 3),
                Arc(3, 2, 5, 0)]
        index = PathIndex(bags, arcs)
        versions = [index.empty]
        for step, eid in enumerate([0, 3, 5, 6, 8, 1, 9, 0, 3, 5]):
            parent = versions[-1] if step % 3 else versions[0]
            versions.append(index.assign(parent, eid, [0, 2, INF][step % 3]))
        versions.append(index.restore(versions[4], 6))
        for version in versions:
            weights = index.materialize_weights(version)
            self.assert_snapshot(index, version, weights)
            leaves = [index._make_leaf(i, tuple(weights[eid] for eid in index._owned[i]), None)
                      for i in range(index.nbags)]
            for lo in range(index.nbags + 1):
                product = index._identity
                for stop in range(lo, index.nbags + 1):
                    if stop > lo:
                        product = index._compose(product, leaves[stop - 1], None)
                    self.assertEqual(index.range_product(version, lo, stop), product)

    def test_online_counts_independent_of_base_length(self):
        records = []
        for count in (63, 255, 1023):
            index = PathIndex([(i, i + 1) for i in range(count)],
                              [Arc(i, i + 1, i, 1) for i in range(count)])
            stats = PathStats()
            version = index.empty
            selected = [(j + 1) * count // 9 for j in range(8)]
            for eid in selected:
                version = index.set_weight(version, eid, 2, stats)
            self.assertEqual(index.distance(version, 0, count, stats), count + 8)
            for eid in selected:
                version = index.restore(version, eid, stats)
            self.assertEqual(index.distance(version, 0, count, stats), count)
            records.append((stats.avl_visits, stats.nodes_built,
                            stats.static_products, stats.linkage_compositions,
                            stats.matrix.closure_calls, stats.matrix.max_boundary))
        self.assertEqual(records[0], records[1])
        self.assertEqual(records[1], records[2])

    def test_bad_inputs_and_wrong_owner(self):
        with self.assertRaises(ValueError):
            PathIndex([(0, 1), (1,), (0, 1)], [])
        with self.assertRaises(ValueError):
            PathIndex([(0,), (1,)], [(0, 1, 0, 1)])
        with self.assertRaises(ValueError):
            PathIndex([(0, 1)], [(0, 1, 0, -1)])
        with self.assertRaises(ValueError):
            PathIndex([(0, 1)], [(0, 1, 0, 1.5)])
        with self.assertRaises(ValueError):
            PathIndex([(0, 1)], [(0, 1, 0, 1), (0, 1, 0, 2)])
        first = PathIndex([(0, 1)], [(0, 1, 0, 1)])
        second = PathIndex([(0, 1)], [(0, 1, 0, 1)])
        with self.assertRaises(ValueError):
            first.distance(second.empty, 0, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
