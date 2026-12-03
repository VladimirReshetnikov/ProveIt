"""Differential tests of online unary and edge edits; pure Python, fixed seeds."""
from itertools import product
import random
import unittest

from inference import TreeBase
from online_overlay import OnlineOverlay


def assignments_joint(base, unary, edges, x, y):
    """Sum the model's defining monomials, with no tree message passing."""
    out = [[0] * base.d for _ in range(base.d)]
    for state in product(range(base.d), repeat=base.n):
        weight = 1
        for v, s in enumerate(state):
            weight = weight * unary.get(v, base.unary[v])[s] % base.p
            if v:
                matrix = edges.get(v, base.kernel[v])
                weight = weight * matrix[state[base.parents[v]]][s] % base.p
        i, j = state[x], state[y]
        out[i][j] = (out[i][j] + weight) % base.p
    return out


def dense_value(base, unary, edges, pins):
    """Independent postorder dynamic program, recomputed across all n sites."""
    table = [u[:] for u in base.unary]
    for v, h in unary.items():
        table[v] = h[:]
    for v, state in pins:
        table[v] = [a if i == state else 0 for i, a in enumerate(table[v])]
    for v in range(base.n - 1, 0, -1):
        subtotal = table[base.parents[v]]
        for i, row in enumerate(edges.get(v, base.kernel[v])):
            subtotal[i] *= sum(a * b for a, b in zip(row, table[v]))
            subtotal[i] %= base.p
    return sum(table[0]) % base.p


def predecessor_lca(parents, u, v):
    ancestors = set()
    while u >= 0:
        ancestors.add(u)
        u = parents[u]
    while v not in ancestors:
        v = parents[v]
    return v


def check_support(test, overlay, unary, edges):
    """Ensure every temporary probe mark and structural LCA was cleaned up."""
    base = overlay.base
    test.assertEqual(overlay.overrides, unary)
    test.assertEqual(overlay.edge_edits, edges)
    marked = set(unary) | set(edges) | {base.parents[v] for v in edges} | {0}
    ordered = sorted(marked, key=base.open.__getitem__)
    active = marked | {predecessor_lca(base.parents, u, v)
                       for u, v in zip(ordered, ordered[1:])}
    test.assertEqual(set(overlay.nodes), active)
    test.assertEqual(set(overlay.parent), active)
    test.assertEqual(set(overlay.kernels), active - {0})
    for v in active - {0}:
        a = base.parents[v]
        while a not in active:
            a = base.parents[a]
        test.assertEqual(overlay.parent[v], a)


def apply_edit(rng, base, overlay, unary, edges, step):
    op = step % 8
    v = rng.randrange(base.n)
    if op in (0, 4) or (base.n == 1 and op not in (2, 6)):
        h = ([0] * base.d if step % 17 == 0 else
             [rng.randrange(-3, base.p + 3) for _ in range(base.d)])
        overlay.set_unary(v, h)
        reduced = [a % base.p for a in h]
        if reduced == base.unary[v]:
            unary.pop(v, None)
        else:
            unary[v] = reduced
    elif op in (2, 6):
        if unary and op == 2:
            v = rng.choice(list(unary))
        if op == 2:
            overlay.reset(v)
        else:
            overlay.set_unary(v, base.unary[v])
        unary.pop(v, None)
    elif op in (1, 3, 5):
        w = rng.randrange(1, base.n)
        # Includes non-symmetric rank-deficient, signed and zero matrices.
        row = [rng.randrange(-2, base.p + 2) for _ in range(base.d)]
        if op == 1:
            a = [row[:] for _ in range(base.d)]
        elif op == 3 and step % 3 == 0:
            a = [[0] * base.d for _ in range(base.d)]
        else:
            a = [[rng.randrange(base.p) for _ in row] for _ in row]
        overlay.set_edge(w, a)
        reduced = [[x % base.p for x in row] for row in a]
        if reduced == base.kernel[w]:
            edges.pop(w, None)
        else:
            edges[w] = reduced
    else:
        w = rng.choice(list(edges)) if edges else rng.randrange(1, base.n)
        if step % 16 == 7:
            overlay.reset_edge(w)
        else:
            overlay.set_edge(w, base.kernel[w])
        edges.pop(w, None)


def small_base(parents, d, p, rng):
    unary = [[rng.randrange(1, p) for _ in range(d)] for _ in parents]
    edges = [None] + [[[rng.randrange(p) for _ in range(d)] for _ in range(d)]
                      for _ in parents[1:]]
    return TreeBase(parents, unary, edges, p)


class OnlineExactInference(unittest.TestCase):
    def test_prefix_group_products_embedded_in_unary_edits(self):
        rng, m, p = random.Random(710803), 16, 257
        parents = [-1] + list(range(2 * m))
        unary = [[1, 1]] + [[2, 1], [1, 1]] * m
        edges = [None] + [[[1, 1], [1, 0]], [[0, 1], [1, -1]]] * m
        base = TreeBase(parents, unary, edges, p)
        overlay = OnlineOverlay(base)
        values = [1] * (m + 1)
        for w in range(1, m + 1):
            overlay.set_unary(2 * w - 1, [1, 1])
        for _ in range(100):
            w, i = rng.randrange(1, m + 1), rng.randrange(1, m + 1)
            values[w] = (values[w] * rng.randrange(1, p)) % p
            overlay.set_unary(2 * w - 1, [1, values[w]])
            prefix = 1
            for t in values[1:i + 1]:
                prefix = prefix * t % p
            self.assertEqual(overlay.marginal(2 * i), [prefix, (2 - prefix) % p])
            overlay.set_unary(2 * i, [2, 1])
            self.assertEqual(overlay.partition(), (2 + prefix) % p)
            self.assertEqual(len(overlay.overrides), m + 1)
            overlay.reset(2 * i)
            self.assertEqual(overlay.partition(), 2)
            self.assertEqual(len(overlay.overrides), m)
            self.assertFalse(overlay.edge_edits)

    def test_cancellation_does_not_erase_marginal_mass(self):
        # Two consistent assignments of weight 1 cancel in F_2. The
        # unnormalized singleton and joint entries remain individually nonzero.
        parents = [-1, 0, 1, 1, 2]
        same = [[1, 0], [0, 1]]
        base = TreeBase(parents, [[1, 1] for _ in parents], [None] + [same] * 4, 2)
        overlay = OnlineOverlay(base)
        self.assertEqual(overlay.partition(), 0)
        self.assertEqual(overlay.joint(4, 3), same)
        self.assertEqual(overlay.marginal(2), [1, 1])
        self.assertEqual(overlay.partition(), 0)
        check_support(self, overlay, {}, {})

    def test_enumerated_histories(self):
        rng = random.Random(993701)
        cases = [([-1], 3, 5), ([-1, 0, 0, 2, 1, 1], 2, 3),
                 ([-1, 0, 1, 2, 3, 4, 5], 2, 101),
                 ([-1, 0, 0, 1, 1], 3, 7), ([-1, 0, 0, 1], 1, 2)]
        for parents, d, p in cases:
            base = small_base(parents, d, p, rng)
            overlay, unary, edges = OnlineOverlay(base), {}, {}
            for t in range(64):
                apply_edit(rng, base, overlay, unary, edges, t)
                x = rng.randrange(base.n)
                y = x if t % 5 == 0 else rng.randrange(base.n)
                expected = assignments_joint(base, unary, edges, x, y)
                total = sum(map(sum, expected)) % p
                self.assertEqual(overlay.partition(), total)
                self.assertEqual(overlay.marginal(x), [sum(row) % p for row in expected])
                check_support(self, overlay, unary, edges)
                self.assertEqual(overlay.joint(x, y), expected)
                check_support(self, overlay, unary, edges)
                self.assertEqual(overlay.partition(), total)

    def test_interleaved_scenarios_against_full_tree(self):
        rng = random.Random(17737)
        n = 191
        # Balanced, arbitrarily numbered binary, and unbranched trees.
        avail, random_tree, degree = [0], [-1], [0] * n
        for w in range(1, n):
            a = rng.choice(avail)
            random_tree.append(a)
            degree[a] += 1
            if degree[a] == 2:
                avail.remove(a)
            avail.append(w)
        for parents in ([-1] + [(w - 1) // 2 for w in range(1, n)],
                        random_tree, [-1] + list(range(n - 1))):
            base = small_base(parents, 3, 1009, rng)
            states = [(OnlineOverlay(base), {}, {}) for _ in range(2)]
            for t in range(105):
                apply_edit(rng, base, *states[t % 2], t // 2)
                for overlay, unary, edges in states:
                    total = dense_value(base, unary, edges, [])
                    x, y = rng.randrange(n), rng.randrange(n)
                    self.assertEqual(overlay.partition(), total)
                    self.assertEqual(overlay.marginal(x), [
                        dense_value(base, unary, edges, [(x, i)]) for i in range(base.d)])
                    if t % 7 == 0:
                        self.assertEqual(overlay.joint(x, y), [
                            [dense_value(base, unary, edges, [(x, i), (y, j)])
                             for j in range(base.d)] for i in range(base.d)])
                    check_support(self, overlay, unary, edges)
                    self.assertEqual(overlay.partition(), total)

    def test_zero_model_recovery_and_nested_parent_child_edges(self):
        parents = [-1, 0, 0, 1, 1, 3, 3]
        z, zeros = [0, 0], [[0, 0], [0, 0]]
        for p in (2, 101):
            base = TreeBase(parents, [z] * len(parents), [None] + [zeros] * 6, p)
            overlay, unary, edges = OnlineOverlay(base), {}, {}
            # Every factor initially annihilates all assignments. Change all and
            # restore all, in an order that repeatedly inserts/removes needed LCAs.
            for insert in (True, False):
                for w in (5, 3, 4, 6, 2, 1, 0):
                    if w:
                        if insert:
                            edges[w] = [[1, 0], [1, 0]]
                            overlay.set_edge(w, edges[w])
                        else:
                            del edges[w]
                            overlay.reset_edge(w)
                    if insert:
                        unary[w] = [1, 0]
                        overlay.set_unary(w, unary[w])
                    else:
                        del unary[w]
                        overlay.reset(w)
                    expected = assignments_joint(base, unary, edges, 5, 2)
                    self.assertEqual(overlay.joint(5, 2), expected)
                    self.assertEqual(overlay.partition(), sum(map(sum, expected)) % p)
                    check_support(self, overlay, unary, edges)
                self.assertEqual(overlay.partition(), int(insert))
            self.assertEqual(set(overlay.nodes), {0})


if __name__ == "__main__":
    unittest.main()
