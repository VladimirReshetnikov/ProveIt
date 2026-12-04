"""Verify every returned edge flow on fresh graphs in its original orientation."""
import random
import unittest

from .transport import CactusTransport
from .verifier import random_cactus, verify_flow


class WitnessTests(unittest.TestCase):
    def test_full_flows(self):
        rng = random.Random(319812)
        comparisons = 0
        for j in range(64):
            n = 1 if j == 0 else rng.randint(3, 36)
            edges = random_cactus(rng, n)
            b = [rng.randint(-8, 8) for _ in range(n-1)]
            b.append(-sum(b))
            index = CactusTransport(n, edges, b)
            solutions = []
            for j in range(8):
                records = []
                revised = list(b)
                for _ in range(j):
                    a, c = rng.randrange(n), rng.randrange(n)
                    t = rng.randint(-20,20)
                    records.extend([(a,t),(c,-t)])
                    revised[a] += t
                    revised[c] -= t
                solutions.append((index.solve(records), revised))
            for solution, revised in reversed(solutions):
                actual_div = [0]*n
                actual_cost = 0
                for i,(u,v,w) in enumerate(edges):
                    flow = solution.edge_flow(i)
                    actual_div[u] += flow
                    actual_div[v] -= flow
                    actual_cost += w*abs(flow)
                self.assertEqual(actual_div, revised)
                self.assertEqual(actual_cost, solution.cost)
                self.assertEqual(actual_cost, verify_flow(n,edges,revised))
                comparisons += 1
        self.assertEqual(comparisons,512)

if __name__ == "__main__":
    unittest.main()
