#!/usr/bin/env python3
"""Seeded numerical demonstrations of successive source regression.

Run from the package root: python3 code/verify_known_order.py
These examples check the implementation; they do not establish the theorem.
"""

from __future__ import annotations

import json
from pathlib import Path
import numpy as np

from known_order_recovery import coefficients_to_mixing, recover_known_order


def main():
    rng = np.random.default_rng(20261202)
    dense = np.tril(rng.integers(-2, 3, size=(8, 8)), k=-1).tolist()
    scenarios = [
        ("cancellation", [[0, 0, 0], [1, 0, 0], [1, -1, 0]], [4, 1, 1], 3000, False),
        ("large_coefficient_cancellation", [[0, 0, 0], [20000, 0, 0], [-100000, 5, 0]], [1, 4, 2], 3000, False),
        ("dense_eight_variables", dense, [1, 2, 3, 4, 8, 10, 12, 16], 6000, False),
        ("unknown_mean_centered", [[0, 0, 0], [3, 0, 0], [-5, 2, 0]], [1, 4, 2], 3001, True),
    ]
    reports = []
    for name, b, variances, m, center in scenarios:
        n = len(b)
        a = coefficients_to_mixing(b)
        sources = rng.standard_normal((m, n)) * np.sqrt(variances)
        x = sources @ np.asarray(a, dtype=float).T
        if center:
            x += np.arange(1, n + 1) * 1000.0
        output = recover_known_order(x, center=center)
        assert output["mixing_matrix"] == a
        assert output["coefficient_matrix"] == b
        recovered = output.pop("recovered_sources")
        expected_sources = sources - np.mean(sources, axis=0) if center else sources
        output.update({"name": name, "true_mixing_matrix": a, "true_coefficient_matrix": b,
                       "source_variances": variances, "all_integer_coefficients_recovered": True,
                       "maximum_source_numerical_error": float(np.max(np.abs(recovered - expected_sources)))})
        reports.append(output)
    target = Path(__file__).resolve().parent.parent / "verification" / "known_order_verification.json"
    target.parent.mkdir(exist_ok=True)
    document = {"seed": 20261202, "numpy_version": np.__version__, "cases": reports,
                "all_checks_passed": True,
                "scope": "Seeded floating-point examples, not a formal or finite-precision universal certificate"}
    target.write_text(json.dumps(document, indent=2) + "\n")
    print(json.dumps({"output": str(target), "cases": len(reports), "all_checks_passed": True,
                      "max_source_errors": {r["name"]: r["maximum_source_numerical_error"] for r in reports}}, indent=2))


if __name__ == "__main__":
    main()
