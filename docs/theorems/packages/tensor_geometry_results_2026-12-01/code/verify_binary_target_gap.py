#!/usr/bin/env python3
"""Independent checks for the fixed-alphabet cyclic all-pairs obstruction.

For b=floor(n^2/4), all q-dimensional target wires are fixed-alphabet;
the individual source branch wires have growing dimension q^b.
Only standard-library Python is required.
"""
import argparse
import json
import math
from pathlib import Path


def all_cut_checks(n, q):
    b = n * n // 4
    branch_dimension = q ** b
    candidate = math.log(2 * branch_dimension + n - 2, q) / b
    smallest = math.inf
    count = 0
    for mask in range(1, (1 << n) - 1):
        size = mask.bit_count()
        crossings = sum(((mask >> i) & 1) != ((mask >> ((i + 1) % n)) & 1)
                        for i in range(n))
        target_exponent = size * (n - size)
        source_rank = crossings * branch_dimension + n - crossings
        target_rank = q ** target_exponent
        # These are exact integer comparisons, over every field.
        assert crossings >= 2 and target_exponent <= b
        assert source_rank >= target_rank
        bound = math.log(source_rank, q) / target_exponent
        smallest = min(smallest, bound)
        count += 1
    assert abs(smallest - candidate) < 1e-12
    return {"n": n, "q": q, "b": b, "cuts_checked": count,
            "all_cuts_admit_exact_matrix_restriction": True,
            "best_flattening_rate_bound": smallest,
            "closed_formula": candidate}


def rate_table(n, q=2):
    b = n * n // 4
    geometric = n / (4 * math.sin(math.pi / (2 * n)) ** 2)
    overhead = n * math.log(n, q) / 2
    rate_lower = b / geometric
    rate_upper = (b + overhead) / geometric
    cost_lower = geometric / (b + overhead)
    cost_upper = geometric / b
    # Evaluate log_q(2 q^b+n-2)/b without constructing q^b.
    tail = math.exp(-b * math.log(q)) if b * math.log(q) < 745 else 0.0
    cut_bound = 1 + math.log(2 + (n - 2) * tail, q) / b
    assert rate_lower <= rate_upper
    assert cost_lower <= cost_upper
    return {"n": n, "q": q, "source_branch_exponent_b": b,
            "target_wire_dimension": q,
            "rate_lower": rate_lower, "rate_upper": rate_upper,
            "cost_lower": cost_lower, "cost_upper": cost_upper,
            "cost_asymptotic_4n_over_pi_squared": 4 * n / math.pi ** 2,
            "best_flattening_rate_bound": cut_bound,
            "guaranteed_flattening_gap": cut_bound / rate_upper,
            "relative_rate_interval_width": overhead / b}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] /
                        "verification" / "binary_target_gap.json")
    args = parser.parse_args()
    cut_checks = [all_cut_checks(n, q) for n in range(3, 15) for q in (2, 3, 5)]
    report = {"status": "PASS", "cut_checks": cut_checks,
              "binary_target_table": [rate_table(n) for n in (3, 4, 5, 10, 20, 50, 100, 1000)],
              "scope": "Exact finite matrix-rank comparisons and numerical evaluations of proved bounds; no numerical proof of the imported spectral theorem is claimed."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "cut_comparisons": sum(x["cuts_checked"] for x in cut_checks),
                      "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
