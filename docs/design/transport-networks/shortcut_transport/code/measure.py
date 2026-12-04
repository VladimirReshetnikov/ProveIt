"""Operation counts for long-path, unit-tariff shortcut queries.

Run with: python code/measure.py > code/measurements.csv
The two counts use different units. The scan count is the number of original
path entries materialized. The index count includes every histogram-arena
lookup, including repeated reads of one record and reads of the zero sentinel.
Neither metric includes preprocessing, arithmetic, LCA or prefix-array access.
"""

import csv
import sys

from tree_oracle import TreeOracle


class CountReads:
    def __init__(self, records):
        self.records = records
        self.reads = 0

    def __getitem__(self, index):
        self.reads += 1
        return self.records[index]


def explicit_scan(flows, base_cost, u, v):
    """On this monotone path the knot list can be built in sorted order."""
    if u > v:
        knots = [0] + [flows[i] for i in range(v + 1, u + 1)]
    else:
        knots = [-flows[i] for i in range(v, u, -1)] + [0]
    # Unit lengths and tariff give each entry, including zero, weight one.
    x = knots[(len(knots) - 1) // 2]
    delta = sum(abs(knot - x) - abs(knot) for knot in knots)
    return (base_cost + delta, x), len(knots) - 1


def measure(n):
    # Flow i crosses edge i -> i-1. Every vertex except the last demands
    # one unit; the last vertex supplies all n-1 units.
    flows = range(n)
    base_cost = n * (n - 1) // 2
    demands = [-1] * (n - 1) + [n - 1]
    oracle = TreeOracle(demands, ((v - 1, v, 1) for v in range(1, n)))
    assert oracle.base_cost == base_cost
    arena = CountReads(oracle._nodes)
    oracle._nodes = arena

    candidates = 48
    quarter = (n - 1) // 4
    path_entries = shortcut_reads = screen_reads = 0
    seen = set()
    for j in range(candidates):
        lo = (17 * j + 3) % quarter
        hi = n - 1 - (31 * j + 5) % quarter
        u, v = (lo, hi) if j % 2 else (hi, lo)
        seen.add((lo, hi))
        before = arena.reads
        threshold = oracle.break_even_price(u, v)
        screen_reads += arena.reads - before
        assert threshold == hi - lo and 1 < threshold

        reference, entries = explicit_scan(flows, base_cost, u, v)
        path_entries += entries
        before = arena.reads
        result = oracle.shortcut(u, v, 1)
        shortcut_reads += arena.reads - before
        assert result == reference, (n, u, v, result, reference)
    assert len(seen) == candidates and screen_reads == 0
    return n, candidates, path_entries, shortcut_reads, screen_reads


if __name__ == "__main__":
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("vertices", "distinct_candidates", "scan_path_entries",
                     "shortcut_histogram_reads", "screen_histogram_reads"))
    for size in (257, 1025, 4097, 16385, 32769):
        writer.writerow(measure(size))
