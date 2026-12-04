"""Exhaustive functional checker for CohortCut's batched-cutoff theorem.

This deliberately substitutes sorting for the linear-time heap-selection oracle.
It validates candidate sufficiency, duplicate handling, and final cutoff logic,
NOT the claimed optimized running time. No third-party packages are required.
"""

from itertools import permutations
from pathlib import Path
import json


def build(values, flags, left=0):
    if len(values) == 1:
        return (values[0] if flags[0] else None, None, None, left)
    middle = len(values) // 2
    a = build(values[:middle], flags[:middle], left)
    b = build(values[middle:], flags[middle:], left + middle)
    live = [x for x in (a[0], b[0]) if x is not None]
    return (min(live) if live else None, a, b, None)


def extreme(values, flags, count):
    root = build(values, flags)
    nodes = []

    def walk(node, depth):
        if node[0] is None:
            return
        nodes.append((node[0], depth, node))
        if node[1] is not None:
            walk(node[1], depth + 1)
            walk(node[2], depth + 1)

    walk(root, 0)
    # Exact-set heap selection is replaced by sorting solely in this checker.
    nodes.sort(key=lambda entry: entry[:2])
    rank = 1
    while True:
        smallest_nodes = nodes[:rank]
        leaves = [(node[3], value) for value, _, node in smallest_nodes
                  if node[1] is None]
        if len(leaves) >= count:
            cutoff = sorted(value for _, value in leaves)[count - 1]
            return [(i, value) for i, value in leaves if value <= cutoff]
        rank = min(len(nodes), 2 * rank)


def repaired_membership(values, mask):
    n = len(values)
    flags = [bool(mask >> i & 1) for i in range(n)]
    k = sum(flags)
    if not k or k == n:
        return {i for i in range(n) if flags[i]}
    selected = [values[i] for i in range(n) if flags[i]]
    unselected = [values[i] for i in range(n) if not flags[i]]
    if min(unselected) > max(selected):
        return {i for i in range(n) if flags[i]}
    target = 1
    cap = min(k, n - k)
    while True:
        candidates_u = extreme(values, [not f for f in flags], target)
        selected_count = min(k, target + 1)
        candidates_s = [
            (i, -value)
            for i, value in extreme([-x for x in values], flags, selected_count)
        ]
        b_t = max(value for _, value in candidates_u)
        a_t = sorted((value for _, value in candidates_s), reverse=True)[target - 1]
        if b_t >= a_t or target == cap:
            break
        target = min(cap, 2 * target)
    cutoff = sorted(value for _, value in candidates_s + candidates_u)[selected_count - 1]
    return {i for i in range(n) if values[i] <= cutoff}


def main():
    cases = 0
    for n in range(1, 7):
        for values in permutations(range(n)):
            for mask in range(1 << n):
                k = mask.bit_count()
                got = repaired_membership(values, mask)
                expected = set(sorted(range(n), key=lambda i: values[i])[:k])
                assert got == expected, (n, values, mask, got, expected)
                cases += 1
        print(f"n={n}: {cases} cumulative configurations")
    print(f"PASS: {cases} exhaustive optimized-cutoff configurations")
    destination = Path(__file__).resolve().parents[1] / "results"
    destination.mkdir(exist_ok=True)
    (destination / "optimized_cutoff.json").write_text(json.dumps({
        "successful": True,
        "configurations": cases,
        "scope": "All score permutations and membership masks for n=1..6.",
        "limitation": "Sorting substitutes for the heap-selection oracle; this checks correctness only.",
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
