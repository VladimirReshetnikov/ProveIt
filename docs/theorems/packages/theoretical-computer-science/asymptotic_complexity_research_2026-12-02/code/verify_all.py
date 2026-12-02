#!/usr/bin/env python3
"""Run the three finite-check programs and summarize their JSON reports."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    report_dir = root / "verification"
    report_dir.mkdir(exist_ok=True)
    jobs = [
        ("quantum", "verify_quantum_degree_removal.py", "quantum_verification.json"),
        ("scalar", "verify_scalar_series.py", "scalar_verification.json"),
        ("algebra", "local_algebras_reference.py", "local_algebras_verification.json"),
    ]
    summary = {}
    for label, script, report in jobs:
        target = report_dir / report
        command = [sys.executable, str(root / "code" / script), "--output", str(target)]
        result = subprocess.run(command, text=True, capture_output=True)
        if result.returncode:
            sys.stdout.write(result.stdout)
            sys.stderr.write(result.stderr)
            raise SystemExit(f"{label}: checks failed with exit code {result.returncode}")
        data = json.loads(target.read_text())
        if label == "quantum":
            count = sum(value["instances"] for value in data.values()
                        if isinstance(value, dict) and "instances" in value)
        elif label == "scalar":
            count = sum(value for key, value in data.items()
                        if key.endswith("_cases") or key.endswith("_checks"))
        else:
            count = data["total_checks"]
        summary[label] = {"status": data["status"], "cases": count, "report": report}
        print(f"{label}: {count:,} checks passed", flush=True)
    summary["scope"] = (
        "Finite reference checks only; no imported asymptotic algorithm is run "
        "and no lower bound is established experimentally."
    )
    (report_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()

