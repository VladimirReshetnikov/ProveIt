#!/usr/bin/env python3
"""Rerun the exact arithmetic checks, saving reproducible JSON results."""
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CHECKS = [
    ("check_iwahori_symmetrizer.py", "iwahori_symmetrizer_checks.json"),
    ("verify_minuscule_satake.py", "minuscule_satake_checks.json"),
    ("verify_iwahori_chain.py", "iwahori_chain_checks.json"),
    ("verify_projector_gluing.py", "projector_validation.json"),
]

def main():
    (ROOT / "results").mkdir(exist_ok=True)
    summary = []
    for script, output in CHECKS:
        result = subprocess.run([sys.executable, str(ROOT / "checks" / script)],
                                cwd=ROOT, capture_output=True, text=True)
        if result.returncode:
            sys.stderr.write(result.stderr)
            raise SystemExit(f"FAILED: {script}")
        data = json.loads(result.stdout)
        (ROOT / "results" / output).write_text(json.dumps(data, indent=2) + "\n")
        summary.append({"script": script, "status": "passed", "result": output})
        print(f"PASS {script}", flush=True)
    (ROOT / "results" / "check_summary.json").write_text(json.dumps({
        "checks": summary,
        "scope": "Exact finite arithmetic consistency checks; not a universal proof or a Lean build."
    }, indent=2) + "\n")

if __name__ == "__main__":
    main()
