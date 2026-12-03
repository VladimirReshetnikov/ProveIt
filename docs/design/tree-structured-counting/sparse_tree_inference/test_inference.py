"""Differential and structural tests for inference.py; run with python -m unittest."""
from itertools import product
import random
import unittest

from inference import TreeBase, _EulerMin


def random_parents(n, rng):
    parents, available, degree = [-1], [0], [0] * n
    for x in range(1, n):
        p = rng.choice(available)
        parents.append(p)
        degree[p] += 1
        if degree[p] == 2:
            available.remove(p)
        available.append(x)
    return parents


def enumerate_marginals(base, changes):
    """Definition of the model: enumerate all assignments with no message passing."""
    n, d, p = base.n, base.d, base.p
    rows = [[0] * d for _ in range(n)]
    for assignment in product(range(d), repeat=n):
        weight = 1
        for x, state in enumerate(assignment):
            weight = weight * changes.get(x, base.unary[x])[state] % p
            if x:
                weight = weight * base.kernel[x][assignment[base.parents[x]]][state] % p
        for x, state in enumerate(assignment):
            rows[x][state] = (rows[x][state] + weight) % p
    return rows


def dense_partition(base, changes):
    """Ordinary postorder sum-product on the entire base tree."""
    msg = [None] * base.n
    for v in reversed(range(base.n)):
        subtotal = changes.get(v, base.unary[v])[:]
        for w in base.children[v]:
            subtotal = [x * y % base.p for x, y in zip(subtotal, msg[w])]
        if v:
            msg[v] = [sum(a * b for a, b in zip(row, subtotal)) % base.p
                      for row in base.kernel[v]]
    return sum(subtotal) % base.p


def make_base(parents, rng, p=101, d=2):
    sample = lambda: rng.randrange(5)
    unary = [[sample() for _ in range(d)] for _ in parents]
    kernels = [None] + [[[sample() for _ in range(d)] for _ in range(d)]
                        for _ in parents[1:]]
    return TreeBase(parents, unary, kernels, p)


class ExactInference(unittest.TestCase):
    def check_closure(self, base, overlay):
        active = set(overlay.overrides) | {0}
        expected = active | {base.lca(u, v) for u in active for v in active}
        self.assertEqual(set(overlay.parent), expected)
        self.assertEqual(set(overlay.kernels), expected - {0})
        self.assertEqual(overlay.events,
                         sorted(t for x in expected for t in (base.open[x], base.close[x])))
        for w in expected - {0}:
            v = base.parents[w]
            while v not in expected:
                v = base.parents[v]
            self.assertEqual(overlay.parent[w], v)
            self.assertIn(w, overlay.children[v])

    def test_small_against_all_assignments(self):
        rng = random.Random(26983)
        for n in range(1, 9):
            for run in range(3):
                base = make_base(random_parents(n, rng), rng, p=(3, 7, 101)[run])
                overlay, changes = base.overlay(), {}
                for step in range(23):
                    x = rng.randrange(n)
                    if step % 3 and x not in changes:
                        h = [rng.randrange(base.p) for _ in range(base.d)]
                        overlay.set_unary(x, h)
                        if h != base.unary[x]:
                            changes[x] = h
                    else:
                        overlay.reset(x)
                        changes.pop(x, None)
                    target = enumerate_marginals(base, changes)
                    self.assertEqual(overlay.partition(), sum(target[0]) % base.p)
                    for q in range(n):
                        self.assertEqual(overlay.marginal(q), target[q])
                        self.check_closure(base, overlay)

    def test_many_site_histories(self):
        rng = random.Random(2647)
        for parents in (random_parents(143, rng), [-1] + list(range(142)),
                        [-1] + [(v - 1) // 2 for v in range(1, 143)]):
            base = make_base(parents, rng, d=3)
            overlays = [base.overlay(), base.overlay()]
            for t in range(130):
                o = overlays[t % 2]
                q = rng.randrange(base.n)
                if t % 4:
                    o.set_unary(q, [rng.randrange(10) for _ in range(base.d)])
                elif o.overrides:
                    o.reset(rng.choice(sorted(o.overrides)))
                else:
                    o.reset(q)
                for o in overlays:
                    self.check_closure(base, o)
                    self.assertEqual(o.partition(), dense_partition(base, o.overrides))
                    q = rng.randrange(base.n)
                    expected = []
                    for i in range(base.d):
                        h = o.overrides.get(q, base.unary[q])
                        pinned = [value if j == i else 0 for j, value in enumerate(h)]
                        expected.append(dense_partition(base, {**o.overrides, q: pinned}))
                    self.assertEqual(o.marginal(q), expected)
                    self.check_closure(base, o)

    def test_zero_can_be_replaced_and_restored(self):
        parents = [-1, 0, 0, 1, 1, 2, 2]
        unary = [[1, 2] for _ in parents]
        unary[1] = [0, 0]
        edge = [[1, 1], [1, 1]]
        base = TreeBase(parents, unary, [None] + [edge] * 6, 101)
        o = base.overlay()
        self.assertEqual(o.partition(), 0)
        for x in (3, 6, 1, 4):
            o.set_unary(x, [3, 2])
        self.assertNotEqual(o.partition(), 0)
        for q, target in enumerate(enumerate_marginals(base, o.overrides)):
            self.assertEqual(o.marginal(q), target)
        o.set_unary(1, [0, 0])
        self.assertEqual(o.partition(), 0)
        self.assertNotIn(1, o.overrides)
        for v in (3, 4, 6):
            o.reset(v)
        self.assertEqual(set(o.parent), {0})

    def test_prefix_product_reduction(self):
        # A fixed pair of opposite shears makes each inactive probe an identity.
        p, m = 101, 8
        identity = [[1, 0], [0, 1]]
        left = [[1, 1], [0, 1]]
        right = [[1, -1], [0, 1]]
        unary, kernel = [[1, 0]], [None]
        data, probes = [], []
        for i in range(m):
            data.append(len(unary))
            unary.append([1, 0])
            kernel.append(identity if i == 0 else right)
            probes.append(len(unary))
            unary.append([1, 1])
            kernel.append(left)
        unary.append([0, 1])
        kernel.append(right)
        base = TreeBase([-1] + list(range(len(unary) - 1)), unary, kernel, p)
        overlay, values = base.overlay(), [1] * m
        for x in data:
            overlay.set_unary(x, [1, 1])
        rng = random.Random(963)
        for _ in range(50):
            i = rng.randrange(m)
            values[i] = rng.randrange(1, p)
            overlay.set_unary(data[i], [values[i], 1])
            prefix = 1
            for j, probe in enumerate(probes):
                prefix = prefix * values[j] % p
                overlay.set_unary(probe, [0, 1])
                self.assertEqual(overlay.partition(), prefix)
                overlay.reset(probe)
                self.assertEqual(overlay.partition(), 0)

    def test_plus_minus_one_rmq(self):
        rng = random.Random(25857)
        for n in (1, 2, 9, 80, 500, 2133):
            a = [0]
            while len(a) < n:
                a.append(a[-1] + rng.choice((-1, 1)))
            rmq = _EulerMin(a)
            for _ in range(600):
                i, j = sorted([rng.randrange(n), rng.randrange(n)])
                k = rmq.query(i, j)
                self.assertLessEqual(i, k)
                self.assertLessEqual(k, j)
                self.assertEqual(a[k], min(a[i:j + 1]))


if __name__ == "__main__":
    unittest.main()
