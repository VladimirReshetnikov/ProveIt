"""Exhaustive and seeded differential checks for single-shortcut sensitivity."""

from itertools import product
from random import Random

from reference_flow import mincost
from tree_oracle import TreeOracle


def run():
    counts = {"trees": 0, "path_segments": 0, "shortcuts": 0, "screens": 0,
              "exchanges": 0, "forced_exchanges": 0}
    rng = Random(11003)

    def check_tree(b, edges, root):
        index = TreeOracle(b, edges, root=root)
        n = len(b)
        base = mincost(b, edges)
        assert index.base_cost == base
        counts["trees"] += 1
        # Obtain per-edge flow independently by cutting the edge and summing
        # the demands on the connected component away from root.
        adj = [[] for _ in b]
        for u, v, w in edges:
            adj[u].append((v, w))
            adj[v].append((u, w))
        parent = {root: None}
        chains = {root: []}
        todo = [root]
        while todo:
            u = todo.pop()
            for v, w in adj[u]:
                if v in parent:
                    continue
                parent[v] = u
                component = {u, v}
                subtree_flow = 0
                visit = [v]
                while visit:
                    x = visit.pop()
                    subtree_flow += b[x]
                    for y, _ in adj[x]:
                        if y not in component:
                            component.add(y)
                            visit.append(y)
                chains[v] = chains[u] + [(v, w, subtree_flow)]
                assert index.subtree[v] == subtree_flow
                todo.append(v)
        for v in range(n):
            chain = chains[v]
            for i, a in enumerate([root] + [u for u, _, _ in chain]):
                part = chain[i:]
                expected_slope = sum(w * ((f > 0) - (f < 0)) for _, w, f in part)
                zero = sum(w for _, w, f in part if f == 0)
                assert index.path_slope(a, v) == (expected_slope, zero)
                for z in (-7, 0, 4):
                    expect = sum(w * abs(f + z) for _, w, f in part)
                    assert index.path_cost(a, v, z) == expect
                counts["path_segments"] += 1
        return index

    def check_shortcut(index, b, edges, u, v, price, reverse, cap):
        best, x = index.shortcut(u, v, price, cap, reverse)
        assert best == mincost(b, edges, [(u, v, price, reverse, cap)])
        assert cap is None or abs(x) <= cap
        # Fix the returned signed flow and solve the residual tree problem.
        changed = list(b)
        changed[u] -= x
        changed[v] += x
        toll = price * x if x >= 0 else -reverse * x
        assert best == mincost(changed, edges) + toll
        counts["shortcuts"] += 1
        if price == reverse:
            predicted = (cap is None or cap > 0) and price < index.break_even_price(u, v)
            assert predicted == (best < index.base_cost)
            counts["screens"] += 1
            if cap is None:
                cost, used, removed = index.best_exchange(u, v, price)
                assert cost == best
                if cost == index.base_cost:
                    assert used == 0 and removed is None
                else:
                    assert used == x and removed is not None
                    # The deleted child's parent-edge must be on the added
                    # cycle and the residual spanning tree must attain best.
                    assert index.ancestor(removed, u) != index.ancestor(removed, v)
                    tree = [(s, t, w) for s, t, w in edges
                            if not ((s == removed and index.ancestor(t, s))
                                    or (t == removed and index.ancestor(s, t)))]
                    assert len(tree) == len(edges)-1
                    assert mincost(b, tree + [(u, v, price)]) == best
                counts["exchanges"] += 1
                if u != v:
                    forced, fixed_flow, child = index.best_exchange(u, v, price, force=True)
                    options = []
                    for j, (s, t, _) in enumerate(edges):
                        below = t if index.ancestor(s, t) else s
                        if index.ancestor(below, u) == index.ancestor(below, v):
                            continue
                        options.append((mincost(b, edges[:j] + edges[j+1:] + [(u, v, price)]), below))
                    assert forced == min(c for c, _ in options) and (forced, child) in options
                    residual = list(b)
                    residual[u] -= fixed_flow
                    residual[v] += fixed_flow
                    assert mincost(residual, edges) + price * abs(fixed_flow) == forced
                    counts["forced_exchanges"] += 1

    # Exhaust every demand pair and both edge weights on a labelled 3-path.
    for a, b, l, m in product(range(-1, 2), range(-1, 2), range(2), range(2)):
        demands = [a, b, -a-b]
        edges = [(0, 1, l), (1, 2, m)]
        index = check_tree(demands, edges, (a + l) % 3)
        for u, v, f, r, cap in product(range(3), range(3), range(3), range(3), (0, 1, None)):
            check_shortcut(index, demands, edges, u, v, f, r, cap)

    for _ in range(180):
        n = rng.randrange(1, 12)
        edges = [(i, rng.randrange(i), rng.randrange(7)) for i in range(1, n)]
        demands = [rng.randrange(-8, 9) for _ in range(n-1)]
        demands.append(-sum(demands))
        root = rng.randrange(n)
        index = check_tree(demands, edges, root)
        for _ in range(14):
            u, v = rng.randrange(n), rng.randrange(n)
            threshold = index.break_even_price(u, v)
            for price in (max(0, threshold-1), threshold, threshold+1):
                check_shortcut(index, demands, edges, u, v, price, price, rng.choice((1, 2, None)))
            check_shortcut(index, demands, edges, u, v, rng.randrange(8), rng.randrange(8),
                           rng.choice((None, 0, 1, 4, 100)))
    return counts


if __name__ == "__main__":
    print(run())
