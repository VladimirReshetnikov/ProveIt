"""Check joint screening, all optimal values and compressed primal certificates."""
from random import Random
from tree_oracle import TreeOracle
from overlay import jointly_improves, solve_overlay
from reference_flow import mincost


def check_case(index, balances, edges, links, edits):
    modified = list(balances)
    for v, value in edits:
        modified[v] += value
    answer = solve_overlay(index, links, edits)
    optimum = mincost(modified, edges, [(u, v, w, w, None) for u, v, w in links])
    assert answer.cost == optimum, (balances, edges, links, edits, answer, optimum)
    # Expand compressed witness and check conservation at every original vertex.
    delivered = [0] * len(balances)
    total = 0
    for a, b, weight in edges:
        if index.ancestor(b, a):
            a, b = b, a
        flow = index.subtree[b]
        for p, v, increment in answer.path_increments:
            if b != p and index.ancestor(p, b) and index.ancestor(b, v):
                flow += increment
        delivered[b] += flow
        delivered[a] -= flow
        total += weight * abs(flow)
    for (u, v, w), f in zip(links, answer.shortcut_flows):
        delivered[u] += f
        delivered[v] -= f
        total += w * abs(f)
    assert delivered == modified and total == optimum
    if not edits:
        assert jointly_improves(index, links) == (optimum < index.base_cost)


def run():
    rng = Random(70799)
    base = [0, 1, -1, 0]
    edges = [(0, 1, 3), (0, 2, 3), (0, 3, 5)]
    links = [(1, 3, 1), (3, 2, 1)]
    index = TreeOracle(base, edges)
    assert index.base_cost == 6 and solve_overlay(index, links).cost == 2
    assert all(not jointly_improves(index, [link]) for link in links)
    assert jointly_improves(index, links)
    check_case(index, base, edges, links, [])
    count = 1
    for n in range(1, 13):
        for repetition in range(45):
            edges = [(rng.randrange(v), v, rng.randrange(9)) for v in range(1, n)]
            balances = [rng.randrange(-12, 13) for _ in range(n-1)]
            balances.append(-sum(balances))
            index = TreeOracle(balances, edges, root=rng.randrange(n))
            links = [(rng.randrange(n), rng.randrange(n), rng.randrange(12))
                     for _ in range(rng.randrange(8))]
            edits = []
            for _ in range(rng.randrange(5)):
                amount = rng.randrange(1, 12)
                edits.extend([(rng.randrange(n), amount), (rng.randrange(n), -amount)])
            for patch in ([], edits):
                check_case(index, balances, edges, links, patch)
                count += 1
    print(f"{count} overlay scenarios checked against explicit min-cost flow and expanded witnesses")


if __name__ == "__main__":
    run()
