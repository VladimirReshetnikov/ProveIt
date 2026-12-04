"""Reproducible structural counters; no elapsed-time performance claims."""

import json
from dataclasses import asdict
from pathlib import Path

from general_tree import Edge, TreeIndex


def chain(nbags):
    bags = [(i, i + 1) for i in range(nbags)]
    tree_edges = [(i, i + 1) for i in range(nbags - 1)]
    edges = [Edge(i, i + 1, 1, i) for i in range(nbags)]
    return TreeIndex(bags, tree_edges, edges)


def main():
    fixed_deviation = []
    for n in (8, 16, 32, 64):
        index = chain(n)
        version = index.baseline.set_edge(n // 2, 3)
        result = version.query(0, n)
        assert result.distance == n + 2
        fixed_deviation.append({"bags": n, "k": 1, "distance": result.distance,
                                "cached_corridors": len(index.corridors),
                                "query": asdict(result.stats)})
    index = chain(64)
    varying_deviation = []
    for k in (0, 1, 2, 4, 8, 16):
        version = index.baseline
        for i in range(k):
            version = version.set_edge((i + 1) * 64 // (k + 1), 2)
        result = version.query(0, 64)
        assert result.distance == 64 + k
        varying_deviation.append({"bags": 64, "k": k, "distance": result.distance,
                                  "query": asdict(result.stats)})
    output = {
        "implementation": "general-tree explicit virtual-skeleton reduction validator",
        "limitations": [
            "Queries contract O(k+1) skeleton nodes explicitly; no logarithmic top tree is implemented here.",
            "The ancestor-corridor cache occupies O(N^2 b^2) words in the worst case.",
            "Counters count exact Python min-plus relaxations, not machine instructions or timings.",
        ],
        "fixed_deviation": fixed_deviation,
        "varying_deviation": varying_deviation,
    }
    path = Path(__file__).resolve().parents[1] / "results" / "general_tree_results.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
