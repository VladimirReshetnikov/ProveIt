"""Workload comparison against a forward/backward graph scan with exact counts.

Run from the code directory. Machine timings vary. Both algorithms produce the
same complete response object for each query with arbitrarily large integers.
"""
from random import Random
from statistics import median
from time import perf_counter

from marked_paths import Histograms, PathIndex
from products import schoolbook_convolution


def scan(outgoing, s, t, marks, max_hits):
    """Two passes on the full graph. Each stored endpoint excludes its own mark."""
    width = max_hits + 1
    n = len(outgoing)
    forward = [[0] * width for _ in outgoing]
    backward = [[0] * width for _ in outgoing]
    selected = set(marks)
    forward[s][0] = backward[t][0] = 1
    for u in range(s, t + 1):
        row = forward[u]
        tagged = [0] + row[:-1] if u in selected else row
        for v in outgoing[u]:
            for j in range(width):
                forward[v][j] += tagged[j]
    for u in range(t - 1, s - 1, -1):
        for v in outgoing[u]:
            row = backward[v]
            tagged = [0] + row[:-1] if v in selected else row
            for j in range(width):
                backward[u][j] += tagged[j]
    total = [0] + forward[t][:-1] if t in selected else forward[t]
    result = Histograms(total, {}, {}, {})
    for u in selected:
        through = schoolbook_convolution(forward[u], backward[u])
        shifted = [0] + through[:-1]
        remaining = [x - y for x, y in zip(total, shifted)]
        result.through[u] = through
        result.knockout[u] = remaining
        result.suppressed[u] = [x + y for x, y in zip(remaining, through)]
    return result


def run():
    layers, lanes = 256, 4
    n = layers * lanes
    graph = [[] for _ in range(n)]
    for level in range(layers - 1):
        for lane in range(lanes):
            u = level * lanes + lane
            graph[u] = [(level + 1) * lanes + pos for pos in (lane, (lane + 1) % lanes)]
    edges = [(u, v, 1) for u, row in enumerate(graph) for v in row]
    rng = Random(20261203)
    queries = [rng.sample(range(1, n - 1), 12) for _ in range(80)]
    start = perf_counter()
    index = PathIndex(n, edges)
    build = perf_counter() - start

    def timed_batch(fn):
        times = []
        for _ in range(3):
            start = perf_counter()
            results = [fn(marks) for marks in queries]
            times.append((perf_counter() - start) / len(queries))
        return results, median(times)

    indexed, lookup = timed_batch(lambda marks: index.query(0, n-1, marks, 3))
    scanned, direct = timed_batch(lambda marks: scan(graph, 0, n-1, marks, 3))
    assert indexed == scanned
    print(f"{n} vertices, {len(edges)} arcs, 80 queries, 12 marks, 4 bins; all answers agree.")
    print(f"Build {build:.4f} s, indexed {1000*lookup:.3f} ms/query, scan {1000*direct:.3f} ms/query.")
    if direct > lookup:
        print(f"Estimated build payback on this workload: {build / (direct - lookup):.1f} queries.")


if __name__ == "__main__":
    run()
