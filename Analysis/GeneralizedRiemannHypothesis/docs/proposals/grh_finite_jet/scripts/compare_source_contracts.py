#!/usr/bin/env python3
"""Compare the immutable Lean source interfaces cited by the report.

This hashes git blobs; it does not elaborate Lean or infer declaration
dependencies. It does not change the checkout. Both commits must be available.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

PINS = [
    "76ce887a3a010b572d8b4c00cc99f3ecbd3ec2bf",
    "e091e5131af582af7dcc6f0ed4c9367f0569c6cc",
    "ca29a241d168a0d21097271e0d0fcf95d6d877d1",
]
BASE = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/"
PATHS = [
    "Main.lean", "Statements.lean", "New/Reduction/MainInequality.lean",
    "New/Reduction/PrimeSums.lean", "New/Reduction/OneSidedBound.lean",
    "New/Reduction/Zeros/PrimeError.lean",
    "New/Reduction/Zeros/PrimeNumberTheorem.lean",
    "New/Reduction/Data/Existence.lean",
    "Lib/Analytic/PrimeNumberTheorem/Tauberian.lean",
    "Lib/Analytic/Primes.lean", "New/Reduction/Zeros/Criterion.lean",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("--output", type=Path, default=
                        Path(__file__).resolve().parents[1] /
                        "artifacts" / "source_contract_comparison.json")
    args = parser.parse_args()
    rows = []
    for name in PATHS:
        hashes = {}
        for pin in PINS:
            blob = subprocess.check_output(
                ["git", "show", pin + ":" + BASE + name], cwd=args.repository)
            hashes[pin] = hashlib.sha256(blob).hexdigest()
        rows.append({"path": BASE + name, "sha256_by_commit": hashes,
                     "identical": len(set(hashes.values())) == 1})
    result = {
        "comparison_commits": PINS,
        "method": "git show immutable blobs and SHA256; source comparison only",
        "files": rows, "all_identical": all(r["identical"] for r in rows),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"files": len(rows), "all_identical": result["all_identical"],
                      "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
