#!/usr/bin/env python3
"""Reproduce the independent algebra checks. No network or Mathlib is required.

This compiles the supplied abstract modules, not the ProveIt GRH development.
Use the official Lean 4.35.0 executable. Python uses only its standard library.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


MODULES = ["CupHomotopy", "PathTransport", "CochainDescent", "SafeCupDescent"]
CHECKS = [
    ("check_bilinear_identities.py", "bilinear_checks.json"),
    ("check_path_obstruction.py", "path_obstruction_checks.json"),
    ("check_bounded_path_obstruction.py", "bounded_path_obstruction_checks.json"),
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PIN = "065d677592940df3a48762d427d3efa6bd3acdef"


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(argv, *, cwd, env=None):
    start = time.monotonic()
    result = subprocess.run(argv, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return result, round(time.monotonic() - start, 3)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.35.0 executable")
    parser.add_argument("--output", type=Path, default=Path("verification"))
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    out = args.output.expanduser().resolve()
    out.mkdir(parents=True, exist_ok=True)
    lean = shutil.which(args.lean)
    if not lean:
        raise SystemExit("Lean executable not found. Pass --lean /absolute/path/to/lean.")
    version_run, _ = run([lean, "--version"], cwd=root)
    version = version_run.stdout.strip()
    if version_run.returncode or not re.search(r"\bversion 4\.35\.0\b", version):
        raise SystemExit("This reproducibility check requires Lean 4.35.0. Observed: " + version)
    (out / "lean_version.txt").write_text(version + "\n", encoding="utf-8")
    summary = {
        "status": "PASS",
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "source_repository_pin": PIN,
        "lean_version": version,
        "scope": "Standalone abstract algebra only; not a build of ProveIt or Mathlib.",
        "allowed_printed_axioms": sorted(ALLOWED_AXIOMS),
        "modules": [],
        "python_checks": [],
        "not_verified": [
            "The concrete period-ring quotient and its induced actions",
            "The crystalline and quantitative safety hypotheses",
            "The continuous subgroup-to-global source adapter",
            "The full GRH development or an integrated source replacement",
            "Net source-line reduction or comparative build performance",
        ],
    }
    failures = []
    with tempfile.TemporaryDirectory(prefix="lean-compiled-", dir=out) as compiled:
        env = os.environ.copy()
        # Use only these newly compiled modules plus Lean's bundled library.
        env["LEAN_PATH"] = compiled
        for module in MODULES:
            source = root / "lean" / (module + ".lean")
            result, elapsed = run(
                [lean, "-o", str(Path(compiled) / (module + ".olean")), source.name],
                cwd=source.parent, env=env)
            (out / (module + ".log")).write_text(result.stdout, encoding="utf-8")
            printed = []
            for theorem, axioms in re.findall(
                    r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout):
                names = [a.strip() for a in axioms.split(",") if a.strip()]
                printed.append({"theorem": theorem, "axioms": names})
                if not set(names) <= ALLOWED_AXIOMS:
                    failures.append(module + ": unexpected printed axioms")
            if result.returncode:
                failures.append(module + ": compiler failure")
            if not printed:
                failures.append(module + ": missing axiom audit output")
            if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
                failures.append(module + ": placeholder detected")
            summary["modules"].append({
                "file": "lean/" + source.name,
                "sha256": sha256(source),
                "physical_lines": len(source.read_text(encoding="utf-8").splitlines()),
                "exit_code": result.returncode,
                "elapsed_seconds_observed": elapsed,
                "printed_axiom_audits": printed,
            })
            print(module + ": " + ("compiled" if not result.returncode else "FAILED"))
            if result.returncode:
                print(result.stdout)
                break
    for checker, output in CHECKS:
        source = root / "checks" / checker
        result, elapsed = run(
            [sys.executable, str(source), "--output", str(out / output)], cwd=root)
        (out / (source.stem + ".log")).write_text(result.stdout, encoding="utf-8")
        data = None
        try:
            data = json.loads((out / output).read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            failures.append(checker + ": missing or invalid JSON")
        if result.returncode or not data or data.get("status") != "PASS":
            failures.append(checker + ": check failure")
        summary["python_checks"].append({
            "file": "checks/" + checker,
            "sha256": sha256(source),
            "exit_code": result.returncode,
            "elapsed_seconds_observed": elapsed,
            "result_file": output,
            "status": data.get("status") if data else "FAIL",
            "check_count": data.get("check_count") if data else None,
        })
        print(checker + ": " + (data.get("status", "FAIL") if data else "FAIL"))
    if failures:
        summary["status"] = "FAIL"
        summary["failures"] = failures
    summary["lean_source_physical_lines"] = sum(m["physical_lines"] for m in summary["modules"])
    summary["printed_axiom_audit_count"] = sum(len(m["printed_axiom_audits"]) for m in summary["modules"])
    (out / "verification.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print("Overall: " + summary["status"])
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
