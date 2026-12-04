"""Differential tests of the uncapped two-shortcut index (standard library)."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from random import Random

from tree_oracle import TreeOracle
from two_chords import two_shortcuts


def explicit_cost(demands, edges, first, second, x, y):
    """Price a witness by changing endpoint supplies and eliminating leaves."""
    residual = list(demands)
    cost = 0
    for (u, v, price), flow in ((first, x), (second, y)):
        residual[u] -= flow
        residual[v] += flow
        cost += price * abs(flow)
    adj = [[] for _ in residual]
    for u, v, w in edges:
        adj[u].append((v, w))
        adj[v].append((u, w))
    parent = [-1] * len(adj)
    length = [0] * len(adj)
    parent[0] = 0
    order = [0]
    for v in order:
        for child, w in adj[v]:
            if parent[child] == -1:
                parent[child], length[child] = v, w
                order.append(child)
    for child in reversed(order[1:]):
        cost += length[child] * abs(residual[child])
        residual[parent[child]] += residual[child]
    assert residual[0] == 0
    return cost


def checked(index, demands, edges, first, second, expected):
    answer = two_shortcuts(index, first, second)
    witness = explicit_cost(demands, edges, first, second, answer.first_flow,
                            answer.second_flow)
    assert answer.cost == expected == witness, (answer, expected, witness, demands,
                                                 edges, first, second)


def exhaustive():
    count = 0
    labels = range(3)
    all_edges = list(combinations(labels, 2))
    shortcuts = list(product(labels, labels, (0, 1)))
    for topology in combinations(all_edges, 2):
        for lengths in product((0, 2), repeat=2):
            edges = [(*e, w) for e, w in zip(topology, lengths)]
            for demands in product((-1, 0, 1), repeat=3):
                if sum(demands):
                    continue
                total = sum(max(0, value) for value in demands)
                grid = list(product(range(-total, total + 1), repeat=2))
                index = TreeOracle(demands, edges, root=count % 3)
                for first, second in combinations_with_replacement(shortcuts, 2):
                    expected = min(explicit_cost(demands, edges, first, second, x, y)
                                   for x, y in grid)
                    checked(index, demands, edges, first, second, expected)
                    count += 1
    return count


def random_cases(trials):
    from reference_flow import mincost

    rng = Random(713771)
    for i in range(trials):
        n = rng.randrange(1, 31)
        edges = [(v, rng.randrange(v), rng.randrange(13)) for v in range(1, n)]
        demands = [rng.randrange(-13, 14) for _ in range(n - 1)]
        demands.append(-sum(demands))
        chords = [tuple((rng.randrange(n), rng.randrange(n), rng.randrange(13)))
                  for _ in range(2)]
        expected = mincost(demands, edges, [(u, v, p, p, None) for u, v, p in chords])
        # Homogeneity in balances and prices lets an integer graph solver
        # independently verify exact rational arithmetic and huge integers.
        demand_scale = (1, Fraction(2, 7), 10**400)[i % 3]
        price_scale = (Fraction(5, 13), 1)[i % 2]
        demands = [v * demand_scale for v in demands]
        edges = [(u, v, w * price_scale) for u, v, w in edges]
        first, second = [(u, v, p * price_scale) for u, v, p in chords]
        index = TreeOracle(demands, edges, root=rng.randrange(n))
        checked(index, demands, edges, first, second, expected * demand_scale * price_scale)


if __name__ == "__main__":
    count = exhaustive()
    print(f"{count} exhaustive integer-grid scenarios passed")
    trials = 750
    random_cases(trials)
    print(f"{trials} seeded comparisons with general minimum-cost flow passed")
