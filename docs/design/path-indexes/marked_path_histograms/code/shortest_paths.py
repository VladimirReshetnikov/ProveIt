"""Checkpoint histograms on shortest routes with positive integer lengths.

Each edge is (source, target, length, mass). Unit masses count routes,
including distinct parallel edges. Run directly for an enumeration test.
"""
from heapq import heappush, heappop
from math import inf
from random import Random
from marked_paths import terminal_histograms


class ShortestPathIndex:
    def __init__(self, n, edges):
        self.n = n
        adjacency = [[] for _ in range(n)]
        for u, v, length, mass in edges:
            if not (0 <= u < n and 0 <= v < n and length > 0):
                raise ValueError("invalid edge or nonpositive length")
            adjacency[u].append((v, length, mass))
        self.distance, self.mass = [], []
        for s in range(n):
            dist = [inf] * n
            weight = [0] * n
            dist[s], weight[s] = 0, 1
            heap = [(0, s)]
            while heap:
                d, u = heappop(heap)
                if d != dist[u]:
                    continue
                for v, length, edge_mass in adjacency[u]:
                    arrival = d + length
                    if arrival < dist[v]:
                        dist[v], weight[v] = arrival, weight[u] * edge_mass
                        heappush(heap, (arrival, v))
                    elif arrival == dist[v]:
                        weight[v] += weight[u] * edge_mass
            self.distance.append(dist)
            self.mass.append(weight)

    def query(self, s, t, marks, max_hits=None, *, backend="schoolbook", threshold=32):
        if not (0 <= s < self.n and 0 <= t < self.n):
            raise ValueError("endpoint out of bounds")
        marks = list(marks)
        if any(not 0 <= v < self.n for v in marks) or len(marks) != len(set(marks)):
            raise ValueError("invalid or duplicate mark")
        if max_hits is None:
            max_hits = len(marks)
        dist, mass = self.distance, self.mass
        marks.sort(key=lambda v: (dist[s][v], v))
        active = {v for v in marks if dist[s][t] < inf and dist[s][v] + dist[v][t] == dist[s][t]}
        kernel = [[mass[u][v] if u in active and v in active and dist[s][u] < dist[s][v]
                   and dist[s][u] + dist[u][v] == dist[s][v] else 0 for v in marks] for u in marks]
        a = [mass[s][v] if v in active else 0 for v in marks]
        b = [mass[v][t] if v in active else 0 for v in marks]
        return terminal_histograms(kernel, a, b, mass[s][t], marks, max_hits,
                                   backend=backend, threshold=threshold)


def verify():
    rng = Random(2141)
    for trial in range(600):
        n = rng.randrange(1, 9)
        edges = [(rng.randrange(n), rng.randrange(n), rng.randint(1, 3), rng.randint(-2, 3))
                 for _ in range(rng.randrange(1, 3 * n + 1))]
        index = ShortestPathIndex(n, edges)
        s, t = rng.randrange(n), rng.randrange(n)
        marks = set(rng.sample(range(n), rng.randint(0, n)))
        cutoff = rng.randint(0, len(marks))
        walks = []
        def visit(path, length, mass):
            if path[-1] == t:
                walks.append((length, mass, marks.intersection(path)))
                return
            for u, v, step, factor in edges:
                if u == path[-1] and v not in path:
                    visit(path + [v], length + step, mass * factor)
        visit([s], 0, 1)
        optimum = min((length for length, _, _ in walks), default=inf)
        shortest = [(mass, subset) for length, mass, subset in walks if length == optimum]
        def histogram(items):
            result = [0] * (cutoff + 1)
            for mass, subset in items:
                if len(subset) <= cutoff:
                    result[len(subset)] += mass
            return result
        backend = "fast" if trial % 2 else "schoolbook"
        got = index.query(s, t, marks, cutoff, backend=backend, threshold=1)
        assert got.total == histogram(shortest)
        for v in marks:
            assert got.suppressed[v] == histogram((w, a - {v}) for w, a in shortest)
            assert got.knockout[v] == histogram((w, a) for w, a in shortest if v not in a)
            assert got.through[v] == histogram((w, a - {v}) for w, a in shortest if v in a)
    print("600 shortest-route comparisons passed (arbitrary endpoints, signed masses).")


if __name__ == "__main__":
    verify()
