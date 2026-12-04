"""Cross-check compiled gadget costs against the original graph, without reduction."""

import random
import unittest

if __package__:
    from .sp_profiles import GadgetTransport, edge, parallel, reduce_cactus, reverse, series
    from .verifier import verify_flow
else:
    from sp_profiles import GadgetTransport, edge, parallel, reduce_cactus, reverse, series
    from verifier import verify_flow


def expand(expression, s, t, edges, balances):
    """Instantiate a parse tree as a raw network and independently compile it."""
    kind, *args = expression
    if kind == 'edge':
        length, = args
        edges.append((s, t, length))
        return edge(length)
    if kind == 'reverse':
        return reverse(expand(args[0], t, s, edges, balances))
    if kind == 'series':
        a, b, supply = args
        middle = len(balances)
        balances.append(supply)
        left = expand(a, s, middle, edges, balances)
        right = expand(b, middle, t, edges, balances)
        return series(left, right, supply)
    a, b = args
    return parallel(expand(a, s, t, edges, balances),
                    expand(b, s, t, edges, balances))


def sample(rng, depth):
    if depth == 0 or rng.random() < 0.25:
        return ('edge', rng.randint(1, 7))
    a = sample(rng, depth - 1)
    b = sample(rng, depth - 1)
    if rng.randrange(2):
        result = ('series', a, b, rng.randint(-4, 4))
    else:
        result = ('parallel', a, b)
    return ('reverse', result) if rng.randrange(3) == 0 else result


class GadgetTests(unittest.TestCase):
    def test_signed_reversal(self):
        f = series(edge(1), edge(2), 3)
        self.assertEqual(f.cost2(0), 12)
        self.assertEqual(reverse(f).cost2(0), 6)
        self.assertEqual(reverse(reverse(f)), f)

    def test_half_integral_lengths(self):
        f = parallel(series(edge(1), edge(2), -5), edge(2))
        self.assertEqual(f.atoms, ((0, 1), (5, 3)))
        self.assertEqual(f.constant, 5)
        edges, balances, offset = reduce_cactus([2, 3], [(0, 1, f)])
        self.assertEqual(edges, [(0, 2, 1), (2, 1, 3)])
        self.assertEqual(sum(balances), 0)
        self.assertEqual(offset, 5)
        q = GadgetTransport([2, 3], [(0, 1, f)])
        for t in range(-9, 10):
            self.assertEqual(q.query([(0,t), (1,-t)]),f.cost2(2+t)//2)

    def test_raw_networks(self):
        # Each instance contains cycles with a shared articulation and a bridge.
        # Randomly reverse the *skeleton* orientation as well as internal gadgets.
        rng = random.Random(3812026)
        skeleton = [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2), (4, 5)]
        for _ in range(32):
            n = 6
            balances = [rng.randint(-4, 4) for _ in range(n)]
            raw = []
            compiled = []
            for s, t in skeleton:
                if rng.randrange(2):
                    s, t = t, s
                f = expand(sample(rng, 3), s, t, raw, balances)
                compiled.append((s,t,f))
            balances[0] -= sum(balances)
            oracle = GadgetTransport(balances[:n], compiled)
            for _ in range(8):
                deltas = [rng.randint(-4,4) for _ in range(n)]
                deltas[-1] = -sum(deltas[:-1])
                modified = list(balances)
                for v, amount in enumerate(deltas):
                    modified[v] += amount
                expected = verify_flow(len(balances), raw, modified)
                self.assertEqual(oracle.query(enumerate(deltas)), expected)

    def test_internal_edit_rejected(self):
        q = GadgetTransport([0, 1], [(0, 1, series(edge(1), edge(2), -1))])
        with self.assertRaises(ValueError):
            q.query({1: 1, 2: -1})


if __name__ == '__main__':
    unittest.main()
