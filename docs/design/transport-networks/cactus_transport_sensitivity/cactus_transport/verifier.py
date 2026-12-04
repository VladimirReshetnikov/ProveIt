"""Independent exact min-cost-flow comparison, using residual shortest paths.

Run with python -m cactus_transport.verifier from the archive root.
No graph decomposition, median, or transport-index code is used by verify_flow.
"""

from collections import Counter
import json
import random


def verify_flow(n, edges, balances):
    """Solve a small, balanced, uncapacitated integral transport instance."""
    if len(balances) != n or sum(balances):
        raise ValueError("balances must sum to zero")
    source, sink = n, n + 1
    graph = [[] for _ in range(n + 2)]
    remaining = sum(max(0, b) for b in balances)

    def arc(u, v, cap, price):
        i, j = len(graph[u]), len(graph[v])
        graph[u].append([v, cap, price, j])
        graph[v].append([u, 0, -price, i])

    for u, v, length in edges:
        arc(u, v, remaining, length)
        arc(v, u, remaining, length)
    for v, b in enumerate(balances):
        if b > 0:
            arc(source, v, b, 0)
        if b < 0:
            arc(v, sink, -b, 0)

    total = 0
    while remaining:
        dist = [None] * len(graph)
        previous = [None] * len(graph)
        dist[source] = 0
        for _ in range(len(graph) - 1):
            improved = False
            for u, outgoing in enumerate(graph):
                if dist[u] is None:
                    continue
                for i, (v, cap, price, _) in enumerate(outgoing):
                    trial = dist[u] + price
                    if cap and (dist[v] is None or trial < dist[v]):
                        dist[v] = trial
                        previous[v] = (u, i)
                        improved = True
            if not improved:
                break
        if dist[sink] is None:
            raise ValueError("no feasible transport")
        v, amount = sink, remaining
        path = []
        while v != source:
            u, i = previous[v]
            path.append((u, i))
            amount = min(amount, graph[u][i][1])
            v = u
        for u, i in path:
            v, _, _, rev = graph[u][i]
            graph[u][i][1] -= amount
            graph[v][rev][1] += amount
        remaining -= amount
        total += amount * dist[sink]
    return total


def random_cactus(rng, n):
    """Glue a fresh path edge or a fresh cycle at an existing vertex."""
    edges, size = [], 1
    while size < n:
        v = rng.randrange(size)
        extra = rng.randint(2, min(7, n - size)) if n - size >= 2 and rng.random() < .72 else 1
        vertices = [v] + list(range(size, size + extra))
        pairs = list(zip(vertices, vertices[1:]))
        if extra > 1:
            pairs.append((vertices[-1], v))
        edges.extend((a, b, rng.randint(1, 9)) for a, b in pairs)
        size += extra
    labels = list(range(n))
    rng.shuffle(labels)
    edges = [(labels[u], labels[v], w) if rng.randrange(2) else
             (labels[v], labels[u], w) for u, v, w in edges]
    rng.shuffle(edges)
    return edges


def run():
    from .transport import CactusTransport, RebuildingTransport

    rng = random.Random(20261203)
    counts = Counter()
    ring = [(i, (i + 1) % 6, 1) for i in range(6)]
    cases = [
        (1, []),
        (6, ring),
        (9, [(i, i + 1, i + 1) for i in range(8)]),
        (9, [(0, i, 3) for i in range(1, 9)]),
        (7, [(0, 1, 1), (1, 2, 4), (2, 0, 2), (2, 3, 2), (3, 4, 3),
             (4, 2, 1), (4, 5, 5), (5, 6, 3)]),
    ]
    for _ in range(100):
        n = rng.randint(3, 23)
        cases.append((n, random_cactus(rng, n)))
    for case, (n, edges) in enumerate(cases):
        b = [rng.randint(-7, 7) for _ in range(n - 1)]
        b.append(-sum(b))
        idx = CactusTransport(n, edges, b)
        assert idx.baseline_cost == verify_flow(n, edges, b)
        counts["baseline_comparisons"] += 1
        for iteration in range(30):
            records = []
            for _ in range(rng.randint(0, min(11, n+1))):
                t = rng.randint(-10, 10)
                records.extend([(rng.randrange(n), t), (rng.randrange(n), -t)])
            if iteration == 0:
                records.extend([(0, 10**24), (n-1, -10**24)])
            trial = b.copy()
            for v, t in records:
                trial[v] += t
            expected = verify_flow(n, edges, trial)
            answer = idx.query(records)
            assert answer == expected, (case, records, expected, answer)
            counts["sparse_query_comparisons"] += 1
        dynamic = RebuildingTransport(n, edges, b, epoch_length=3)
        trial = b.copy()
        for _ in range(12):
            u, v, amount = rng.randrange(n), rng.randrange(n), rng.randint(-9, 9)
            trial[u] += amount
            trial[v] -= amount
            expected = verify_flow(n, edges, trial)
            assert dynamic.transfer(u, v, amount) == dynamic.current_cost == expected
            counts["online_update_comparisons"] += 1
    counts["graphs"] = len(cases)
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
