#!/usr/bin/env python3
"""Independent finite truth-table checks of rank_histogram.py."""
from collections import Counter
import json
from pathlib import Path
import random

from rank_spectrum import Quadratic, value, parity
from rank_histogram import rank_histogram, walsh_container


def direct_walsh(values):
    """Independent in-place fast Walsh transform of the sign truth table."""
    out = [1 - 2 * bit for bit in values]
    width = 1
    while width < len(out):
        for first in range(0, len(out), 2 * width):
            for j in range(first, first + width):
                left, right = out[j], out[j + width]
                out[j], out[j + width] = left + right, left - right
        width *= 2
    return out


def check_direct(q, forms):
    values = [value(q, forms, x) for x in range(1 << q.n)]
    walsh = direct_walsh(values)
    expected = Counter(
        sum(values[x] for x in range(1 << q.n) if not parity(a & x))
        for a in range(1, 1 << q.n)
    )
    output = rank_histogram(q, forms)
    assert output["total_weight"] == sum(values)
    assert {x["value"]: x["count"] for x in output["walsh_histogram"]} == dict(Counter(walsh))
    assert {x["weight"]: x["count"] for x in output["hyperplane_weight_histogram"]} == dict(expected)
    assert output["walsh_moments"] == [
        sum(w ** j for w in walsh) for j in range(len(output["walsh_moments"]))
    ]
    assert set(walsh) <= set(output["walsh_container"])
    return output


def run():
    checks = 0
    # Exhaust all 128 quadratic parts on three variables, both with and
    # without the cubic monomial. This tests the dimension endpoint.
    for mask in range(128):
        q = Quadratic.from_terms(
            3, mask & 1,
            [i for i in range(3) if mask >> (1 + i) & 1],
            [pair for j, pair in enumerate([(0, 1), (0, 2), (1, 2)])
             if mask >> (4 + j) & 1],
        )
        for forms in [(0, 0, 0), (1, 2, 4)]:
            check_direct(q, forms)
            checks += 1

    rng = random.Random(20261201)
    random_checks = 0
    for n in range(1, 9):
        for _ in range(12):
            q = Quadratic.from_terms(
                n, rng.randrange(2),
                [i for i in range(n) if rng.randrange(2)],
                [(i, j) for i in range(n) for j in range(i) if rng.randrange(2)],
            )
            forms = tuple(rng.randrange(1 << n) for _ in range(3))
            check_direct(q, forms)
            random_checks += 1

    # Exercise every radical-coupling case t=0,1,2,3 and pair count s=0,1.
    structural_checks = 0
    for t in range(4):
        for s in range(2):
            n = 3 + t + 2 * s + 1
            pairs = [(i, 3 + i) for i in range(t)]
            pairs += [(3 + t + 2 * j, 4 + t + 2 * j) for j in range(s)]
            q = Quadratic.from_terms(n, quadratic=pairs)
            output = check_direct(q, (1, 2, 4))
            assert output["structure"]["s"] == s
            assert output["structure"]["t"] == t
            structural_checks += 1

    # A 64-variable check represents 2**64-1 hyperplanes, with known exact
    # five-level multiplicities. No truth-table enumeration is used here.
    large_cases = []
    for c in [0, 1]:
        n, m, d = 64, 1 << 60, 1 << 64
        q = Quadratic.from_terms(n, c, [1, 3], [(1, 2), (0, 3)])
        output = rank_histogram(q, (1, 2, 4))
        expected = {2 * m: 1, 3 * m: 6 if not c else 2, 4 * m: d - 11,
                    5 * m: 2 if not c else 6, 6 * m: 1}
        assert {x["weight"]: x["count"] for x in output["hyperplane_weight_histogram"]} == expected
        assert output["total_weight"] == d // 2
        assert output["base_value"] == c
        large_cases.append(output)

    report = {
        "status": "all checks passed",
        "exhaustive_three_variable_cases": checks,
        "random_truth_table_cases": random_checks,
        "structural_cases": structural_checks,
        "largest_direct_dimension": 9,
        "large_dimension": 64,
        "large_dimension_cases": large_cases,
        "scope": (
            "Exact finite Boolean and algorithmic checks. These do not validate "
            "the imported elliptic-curve theorems or replace the general proof."
        ),
    }
    destination = Path(__file__).resolve().parents[1] / "evidence" / "rank_histogram_checks.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: val for key, val in report.items() if key != "large_dimension_cases"}, indent=2))
    print("Wrote:", destination)
    return report


if __name__ == "__main__":
    run()

