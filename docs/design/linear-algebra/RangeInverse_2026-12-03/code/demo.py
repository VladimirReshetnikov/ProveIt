"""Small exact branching example. Run: python3 code/demo.py"""

from dataclasses import asdict
import json
from pathlib import Path

from rangeinverse import DenseInverseBackend, RangeInverse


def main():
    p = 101
    a = [[4 * int(i == j) + 1 for j in range(4)] for i in range(4)]
    backend = DenseInverseBackend(p)
    index = RangeInverse(a, p, backend)
    base = index.initial
    left = index.rectangle_add(base, 0, 3, 1, 4, 2)
    left_route = asdict(index.last_route)
    right = index.rectangle_add(base, 0, 4, 0, 4, 1)
    right_route = asdict(index.last_route)
    result = {
        "field": p,
        "initial_matrix": a,
        "semantics": "All intervals are half-open; results are residues modulo p.",
        "backend": "Dense immutable Sherman-Morrison, O(n^2) per entry update.",
        "versions": [
            {"name": "base", "parent": None,
             "determinant": index.determinant(base),
             "inverse_entry_0_0": index.inverse_entry(base, 0, 0),
             "whole_inverse_sum": index.inverse_sum(base, 0, 4, 0, 4)},
            {"name": "left", "parent": "base",
             "update": {"rows": [0, 3], "columns": [1, 4], "delta": 2},
             "determinant": index.determinant(left),
             "inverse_entry_0_0": index.inverse_entry(left, 0, 0),
             "whole_inverse_sum": index.inverse_sum(left, 0, 4, 0, 4),
             "route": left_route},
            {"name": "right", "parent": "base",
             "update": {"rows": [0, 4], "columns": [0, 4], "delta": 1},
             "determinant": index.determinant(right),
             "inverse_entry_0_0": index.inverse_entry(right, 0, 0),
             "whole_inverse_sum": index.inverse_sum(right, 0, 4, 0, 4),
             "route": right_route},
        ],
        "base_determinant_after_both_forks": index.determinant(base),
        "simultaneous_what_if": asdict(index.what_if(
            left, [(0, 2, 1, 4, -2), (1, 4, 0, 2, 3)], (0, 4, 0, 4))),
        "backend_counters": asdict(backend.counters),
        "adapter_counters": asdict(index.counters),
    }
    output = Path(__file__).resolve().parent.parent / "verification" / "demo_results.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
