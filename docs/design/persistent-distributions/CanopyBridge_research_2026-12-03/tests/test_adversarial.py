"""Independent adversarial checks for CanopyBridge's public contract.

These tests use exact dense arithmetic, never the implementation's segment-tree
helpers. They are executable evidence, not formal verification or a proof of
the asymptotic bounds.
"""

from fractions import Fraction
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from canopybridge import CanopyBridge, QueryStats, TreeGeometry, UpdateStats


Q = Fraction


def tree_data(parent, weights):
    """Independent linear traversal; handles non-topological vertex names."""
    children = [[] for _ in parent]
    root = parent.index(-1)
    for vertex, p in enumerate(parent):
        if p != -1:
            children[p].append(vertex)
    stack, order = [root], []
    while stack:
        vertex = stack.pop()
        order.append(vertex)
        stack.extend(children[vertex])
    masses = [Q(w) for w in weights]
    for vertex in reversed(order):
        if parent[vertex] != -1:
            masses[parent[vertex]] += masses[vertex]
    return children, masses


def dense_scale(parent, weights, vertex, factor):
    answer = list(weights)
    children, _ = tree_data(parent, weights)
    stack = [vertex]
    while stack:
        v = stack.pop()
        answer[v] *= factor
        stack.extend(children[v])
    return answer


def dense_cost(parent, lengths, left, right, normalize=True):
    a, b = sum(left), sum(right)
    if normalize:
        if a <= 0 or b <= 0:
            raise ValueError("normalization requires positive totals")
        x = [Q(w) / a for w in left]
        y = [Q(w) / b for w in right]
    else:
        if a != b:
            raise ValueError("balanced transport requires equal totals")
        x, y = left, right
    _, sx = tree_data(parent, x)
    _, sy = tree_data(parent, y)
    return sum(Q(lengths[v]) * abs(sx[v] - sy[v])
               for v in range(len(parent)) if parent[v] != -1)


class AdversarialCanopyTests(unittest.TestCase):
    def assert_snapshot(self, version, parent, weights):
        expected = tuple(Q(x) for x in weights)
        self.assertEqual(version.weights(), expected)
        self.assertEqual(version.total, sum(expected))
        _, subtree = tree_data(parent, expected)
        for vertex in range(len(parent)):
            self.assertEqual(version.weight(vertex), expected[vertex])
            self.assertEqual(version.subtree_mass(vertex), subtree[vertex])

    def assert_pair(self, bridge, parent, lengths, left, right, normalize=True):
        lv, lw = left
        rv, rw = right
        expected = dense_cost(parent, lengths, lw, rw, normalize)
        self.assertEqual(bridge.distance(lv, rv, normalize=normalize), expected)
        self.assertEqual(bridge.distance(rv, lv, normalize=normalize), expected)

    def test_zero_subtrees_then_regrowth_and_old_snapshots(self):
        n = 33
        parent, lengths = [-1] + list(range(n - 1)), [0] + [1] * (n - 1)
        bridge = CanopyBridge(TreeGeometry(parent, lengths))
        weights = [Q(1)] * n
        version = bridge.build(weights)
        snapshots = [(version, list(weights))]
        actions = [("sub", 11, 0), ("set", 26, 7), ("sub", 17, 0),
                   ("set", 32, Q(3, 7)), ("all", 0, 0),
                   ("set", 20, 5), ("sub", 7, Q(9, 2)),
                   ("sub", 19, 0), ("set", 1, Q(8, 3)),
                   ("set", 32, Q(2, 3))]
        for kind, vertex, amount in actions:
            if kind == "sub":
                version = version.scale_subtree(vertex, amount)
                weights = dense_scale(parent, weights, vertex, amount)
            elif kind == "set":
                version = version.set_weight(vertex, amount)
                weights = list(weights)
                weights[vertex] = amount
            else:
                version = version.scale_all(amount)
                weights = [w * amount for w in weights]
            snapshots.append((version, list(weights)))
        for v, w in snapshots:
            self.assert_snapshot(v, parent, w)
        positive = [s for s in snapshots if sum(s[1]) > 0]
        for left in positive:
            for right in positive:
                self.assert_pair(bridge, parent, lengths, left, right)

    def test_temporary_nonmonotonicity_at_subtree_boundary(self):
        # The scaling step makes S(20) exceed the old S(19), before the proper
        # ancestor repair. Only finished versions may justify monotonicity.
        n = 65
        parent = [-1] + list(range(n - 1))
        lengths = [0] + [Q((v % 5) + 1, 3) for v in range(1, n)]
        bridge = CanopyBridge(TreeGeometry(parent, lengths))
        weights = [Q((v % 3) + 1) for v in range(n)]
        base = bridge.build(weights)
        branches = [(base, weights)]
        for vertex, factor in [(20, 64), (31, 0), (1, Q(1, 97)),
                               (47, 129), (32, Q(7, 11))]:
            v = base.scale_subtree(vertex, factor)
            w = dense_scale(parent, weights, vertex, factor)
            branches.append((v, w))
            z = v.scale_subtree(vertex // 2 + 1, 0).set_weight(64, 13)
            zw = dense_scale(parent, w, vertex // 2 + 1, 0)
            zw[64] = Q(13)
            branches.append((z, zw))
        for left in branches:
            self.assert_snapshot(left[0], parent, left[1])
            for right in branches:
                self.assert_pair(bridge, parent, lengths, left, right)

    def test_mixed_heavy_chains_with_nonzero_additive_tags(self):
        n = 127
        parent = [-1] + [(v - 1) // 2 for v in range(1, n)]
        lengths = [0] + [Q(v % 7, 4) for v in range(1, n)]
        bridge = CanopyBridge(TreeGeometry(parent, lengths))
        initial = [Q(0 if v % 4 == 0 else v % 9 + 1) for v in range(n)]
        snapshots = [(bridge.build(initial), initial)]
        rng = random.Random(48791)
        for step in range(75):
            version, old = snapshots[rng.randrange(len(snapshots))]
            weights = list(old)
            vertex = rng.randrange(n)
            if step % 3 == 0:
                factor = rng.choice([Q(0), Q(1, 5), Q(3), Q(17, 2)])
                version = version.scale_subtree(vertex, factor)
                weights = dense_scale(parent, weights, vertex, factor)
            elif step % 3 == 1:
                value = Q(rng.randrange(40), rng.randrange(1, 6))
                version = version.set_weight(vertex, value)
                weights[vertex] = value
            else:
                factor = rng.choice([Q(0), Q(2, 3), Q(11)])
                version = version.scale_all(factor)
                weights = [w * factor for w in weights]
            if sum(weights) == 0:
                version = version.set_weight(vertex, 1)
                weights[vertex] = Q(1)
            snapshots.append((version, weights))
            other = snapshots[rng.randrange(len(snapshots))]
            self.assert_pair(bridge, parent, lengths, snapshots[-1], other)
        for index in [0, 1, 7, 19, 37, 59, 75]:
            self.assert_snapshot(snapshots[index][0], parent, snapshots[index][1])

    def test_star_and_global_normalization(self):
        n = 129
        parent, lengths = [-1] + [0] * (n - 1), [0] + [1] * (n - 1)
        bridge = CanopyBridge(TreeGeometry(parent, lengths))
        weights = [Q(3)] + [Q(v % 7) for v in range(1, n)]
        base = bridge.build(weights)
        branches = [(base, weights)]
        for vertex in [1, 2, 17, 63, 64, 65, 127, 128]:
            changed = base.set_weight(vertex, Q(23, 3)).scale_all(Q(37, 5))
            dense = list(weights)
            dense[vertex] = Q(23, 3)
            dense = [w * Q(37, 5) for w in dense]
            branches.append((changed, dense))
        for left in branches:
            for right in branches:
                self.assert_pair(bridge, parent, lengths, left, right)

    def test_deep_chain_without_geometry_recursion(self):
        n = 4097
        parent, lengths = [-1] + list(range(n - 1)), [0] + [1] * (n - 1)
        bridge = CanopyBridge(TreeGeometry(parent, lengths))
        weights = [Q(1)] * n
        base = bridge.build(weights)
        v = base.scale_subtree(1365, Q(7, 3)).set_weight(n - 1, 0)
        w = dense_scale(parent, weights, 1365, Q(7, 3))
        w[-1] = Q(0)
        self.assert_pair(bridge, parent, lengths, (base, weights), (v, w))
        zero = v.scale_all(0)
        regrown = zero.set_weight(n - 1, Q(7, 3)).set_weight(0, 2)
        dense = [Q(0)] * n
        dense[-1], dense[0] = Q(7, 3), Q(2)
        self.assert_pair(bridge, parent, lengths, (regrown, dense), (base, weights))
        self.assertEqual(base.weights(), tuple(weights))
        self.assertEqual(v.weights(), tuple(w))
        self.assertEqual(zero.total, 0)

    def test_nonzero_root_and_permuted_vertex_names(self):
        n = 47
        rng = random.Random(641)
        permutation = list(range(n))
        rng.shuffle(permutation)
        parent = [None] * n
        lengths = [None] * n
        for old in range(n):
            new = permutation[old]
            parent[new] = -1 if old == 0 else permutation[(old - 1) // 2]
            lengths[new] = Q(0) if old == 0 else Q(old % 9, 5)
        root = permutation[0]
        self.assertNotEqual(root, 0)
        bridge = CanopyBridge(TreeGeometry(parent, lengths, root=root))
        weights = [Q(v % 5) for v in range(n)]
        a = bridge.build(weights)
        vertex = permutation[2]
        b = a.scale_subtree(vertex, Q(8, 3)).set_weight(permutation[46], 19)
        dense = dense_scale(parent, weights, vertex, Q(8, 3))
        dense[permutation[46]] = Q(19)
        self.assert_snapshot(b, parent, dense)
        self.assert_pair(bridge, parent, lengths, (a, weights), (b, dense))

    def test_old_snapshot_replay_is_history_independent(self):
        n = 255
        parent = [-1] + [(v - 1) // 2 for v in range(1, n)]
        lengths = [0] + [1] * (n - 1)
        bridge = CanopyBridge(TreeGeometry(parent, lengths))
        weights = [Q(v % 13 + 1) for v in range(n)]
        base = bridge.build(weights)
        reference = bridge.build(weights)
        old = base.scale_subtree(1, Q(5, 3)).set_weight(254, 2)
        old_weights = dense_scale(parent, weights, 1, Q(5, 3))
        old_weights[254] = Q(2)
        counts = []
        for _ in range(80):
            stats = UpdateStats()
            replay = base.scale_subtree(1, 0, stats=stats)
            replay = replay.set_weight(253, Q(17, 3), stats=stats)
            dense = dense_scale(parent, weights, 1, 0)
            dense[253] = Q(17, 3)
            self.assert_pair(bridge, parent, lengths, (replay, dense), (old, old_weights))
            counts.append((stats.total_core_allocations, stats.primary_update_visits))
        self.assertEqual(len(set(counts)), 1)
        self.assertEqual(bridge.distance(base, reference), 0)
        self.assert_snapshot(base, parent, weights)
        self.assert_snapshot(old, parent, old_weights)

    def test_zero_total_and_equal_total_contracts(self):
        bridge = CanopyBridge(TreeGeometry([-1, 0, 0], [0, 2, 5]))
        zero = bridge.build([0, 0, 0])
        a = bridge.build([0, 2, 1])
        b = a.set_weight(1, 0).set_weight(2, 3)
        self.assertEqual(bridge.distance(zero, zero, normalize=False), 0)
        self.assertEqual(bridge.distance(a, b, normalize=False), 14)
        self.assertEqual(bridge.distance(a, b), Q(14, 3))
        for left, right in [(zero, zero), (zero, a), (a, zero)]:
            with self.assertRaises(ValueError):
                bridge.distance(left, right)
        with self.assertRaises(ValueError):
            bridge.distance(a, a.scale_all(2), normalize=False)

    def test_single_vertex_and_zero_length_edges(self):
        singleton = CanopyBridge(TreeGeometry([-1], [0]))
        a = singleton.build([3])
        self.assertEqual(singleton.distance(a, a.set_weight(0, 1000)), 0)
        self.assertEqual(singleton.distance(a.scale_all(0), a.scale_all(0),
                                            normalize=False), 0)
        bridge = CanopyBridge(TreeGeometry([-1, 0, 0, 1, 2], [0, 0, 0, 0, 0]))
        left, right = bridge.build([0, 0, 0, 1, 0]), bridge.build([0, 0, 0, 0, 1])
        self.assertEqual(bridge.distance(left, right), 0)

    def test_inverse_scalings_and_canceling_histories(self):
        n = 63
        parent = [-1] + [(v - 1) // 2 for v in range(1, n)]
        lengths = [0] + [Q(v % 11, 7) for v in range(1, n)]
        bridge = CanopyBridge(TreeGeometry(parent, lengths))
        weights = [Q(v % 5 + 1, 3) for v in range(n)]
        base = bridge.build(weights)
        branch = base
        for vertex in [1, 2, 3, 4, 7, 15, 31]:
            branch = branch.scale_subtree(vertex, Q(7, 13))
            branch = branch.scale_subtree(vertex, Q(13, 7))
            branch = branch.set_weight(vertex, 999)
            branch = branch.set_weight(vertex, weights[vertex])
        self.assertEqual(branch.weights(), tuple(weights))
        self.assertEqual(bridge.distance(branch, base), 0)
        self.assertEqual(bridge.distance(branch, base, normalize=False), 0)

    def test_global_scale_keeps_core_identity_and_constant_query_work(self):
        n = 1023
        parent = [-1] + [(v - 1) // 2 for v in range(1, n)]
        bridge = CanopyBridge(TreeGeometry(parent, [0] + [1] * (n - 1)))
        base = bridge.build([1] * n)
        us, qs = UpdateStats(), QueryStats()
        changed = base.scale_all(Q(123, 17), stats=us)
        self.assertEqual(us.total_core_allocations, 0)
        self.assertEqual(bridge.distance(base, changed, stats=qs), 0)
        self.assertEqual(qs.total_visits, 1)
        # Repeat this old-version comparison after many independently built
        # descendants; mutable caches must not alter either value or work.
        for vertex in [127, 255, 511, 1022]:
            changed.set_weight(vertex, 0)
        qs2 = QueryStats()
        self.assertEqual(bridge.distance(base, changed, stats=qs2), 0)
        self.assertEqual(qs2.total_visits, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
