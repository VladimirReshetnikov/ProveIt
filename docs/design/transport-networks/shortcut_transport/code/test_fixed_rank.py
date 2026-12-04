"""Compare exact-rational fixed-rank queries with an independent flow solver."""

from fractions import Fraction
from math import lcm
from random import Random

from fixed_rank import _feasible_cell, _normals, solve_fixed_rank
from reference_flow import mincost
from tree_oracle import TreeOracle


def check(demands, edges, links, edits, root):
    index = TreeOracle(demands, edges, root=root)
    ans = solve_fixed_rank(index, links, edits)
    actual = list(demands)
    for v, delta in edits:
        actual[v] += delta
    scale_b = lcm(*(b.denominator for b in actual))
    scale_p = lcm(*(p.denominator for _, _, p in [*edges, *links]))
    expected = mincost([int(b * scale_b) for b in actual],
                       [(u, v, int(p * scale_p)) for u, v, p in edges],
                       [(u, v, int(p * scale_p), int(p * scale_p), None)
                        for u, v, p in links])
    assert ans.cost == Fraction(expected, scale_b * scale_p), (ans, demands, edges, links, edits)

    # Reprice the returned shortcut vector on the original tree by subtree sums.
    res = list(actual)
    cost = 0
    for (u, v, p), x in zip(links, ans.shortcut_flows):
        res[u] -= x
        res[v] += x
        cost += p * abs(x)
    for u, v, price in edges:
        child = v if index.ancestor(u, v) else u
        flow = sum(b for i, b in enumerate(res) if index.ancestor(child, i))
        cost += price * abs(flow)
        change = sum(d for top, bottom, d in ans.path_increments
                     if child != top and index.ancestor(top, child) and index.ancestor(child, bottom))
        assert flow == index.subtree[child] + change
    assert cost == ans.cost


def test():
    # Standalone degenerate geometry: rank-two constraints in four dimensions.
    rows = [((1, -1, 0, 0), -2), ((-1, 1, 0, 0), 3), ((0, 0, 1, -1), -4)]
    y = _feasible_cell(rows, 4)
    assert all(sum(a*b for a,b in zip(r,y)) <= t for r,t in rows)
    assert set(_normals([(1, 0), (2, 0)], 2)) == {(1, 0), (0, 1)}

    check([3, 2, -1, -4], [(0,1,3), (1,2,9), (2,3,2)],
          [(0,2,1), (1,3,1), (0,3,Fraction(7,5))], [], 2)
    check([0], [], [(0,0,0)] * 4, [(0,1), (0,-1)], 0)
    rng = Random(971028)
    counts = [30, 45, 55, 36, 8]
    for h, trials in enumerate(counts):
        for _ in range(trials):
            n = rng.randrange(1, 10)
            def rational(lo, hi):
                return Fraction(rng.randint(lo, hi), rng.randint(1, 4))
            edges = [(v, rng.randrange(v), rational(0, 6)) for v in range(1, n)]
            demands = [rational(-5, 5) for _ in range(n - 1)]
            demands.append(-sum(demands))
            links = [(rng.randrange(n), rng.randrange(n), rational(0, 5)) for _ in range(h)]
            edits = [(rng.randrange(n), rational(-3, 3)) for _ in range(rng.randrange(4))]
            if edits:
                edits.append((rng.randrange(n), -sum(d for _,d in edits)))
            check(demands, edges, links, edits, rng.randrange(n))
    # Force every cycle through the same middle edge, make links cheap, and
    # supply vertices on both sides with heterogeneous fractional amounts.
    overlap_trials = 64
    for i in range(overlap_trials):
        n, h = 10, 3 + i % 2
        edges = [(v, v + 1, Fraction(rng.randrange(4, 15), rng.randrange(1, 4))
                  ) for v in range(n - 1)]
        demands = [Fraction(rng.randrange(-12, 13), rng.randrange(1, 7))
                   for _ in range(n - 1)]
        demands.append(-sum(demands))
        links = [(rng.randrange(5), rng.randrange(5, 10), Fraction(rng.randrange(5), 6))
                 for _ in range(h)]
        if i % 2:
            a, b, p = links[0]
            links[0] = b, a, p
        edits = [(1, Fraction(7, 3)), (5, Fraction(-18, 7)), (9, Fraction(5, 21))]
        check(demands, edges, links, edits, rng.randrange(n))
    print(f"{sum(counts)+overlap_trials+2} exact fixed-rank scenarios passed (0 to 4 links), plus degenerate LP checks")


if __name__ == "__main__":
    test()
