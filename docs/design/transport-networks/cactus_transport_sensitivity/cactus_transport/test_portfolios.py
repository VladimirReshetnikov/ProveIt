"""Check the four-value reduction on edge-disjoint zones sharing vertices."""
import itertools
import unittest
from .transport import CactusTransport

class PortfolioTest(unittest.TestCase):
    def test_all_portfolios(self):
        # Three triangles meeting at vertex zero, with unequal lengths.
        edges = []
        for j in range(3):
            a,b = 1+2*j, 2+2*j
            edges.extend([(0,a,1+j),(a,b,2),(b,0,4)])
        baseline = [-3,5,-2,1,3,-2,-2]
        index = CactusTransport(7, edges, baseline)
        val = index.baseline_cost
        choices = []
        for j in range(3):
            a,b = 1+2*j, 2+2*j
            red = [(a,4),(0,-4)]
            blue = [(a,-3),(b,3)]
            u,v = index.query(red)-val, index.query(blue)-val
            w = index.query(red+blue)-val-u-v
            choices.append((red,blue,u,v,w))
        for x in itertools.product((0,1),repeat=3):
            for y in itertools.product((0,1),repeat=3):
                changes = []
                pred = val
                for bit,other,(red,blue,u,v,w) in zip(x,y,choices):
                    if bit: changes.extend(red)
                    if other: changes.extend(blue)
                    pred += u*bit+v*other+w*bit*other
                self.assertEqual(index.query(changes),pred)

if __name__ == "__main__":
    unittest.main()
