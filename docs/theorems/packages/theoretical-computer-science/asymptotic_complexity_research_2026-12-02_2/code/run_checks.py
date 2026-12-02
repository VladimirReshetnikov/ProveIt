#!/usr/bin/env python3
"""Run the finite verification suite and keep per-script execution logs."""
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ("verify_serial_memory.py", "verify_tensor.py", "verify_smoothness.py")


def main() -> None:
    checks = ROOT / "checks"
    checks.mkdir(exist_ok=True)
    results = []
    for filename in SCRIPTS:
        print(f"Running {filename}", flush=True)
        result = subprocess.run([sys.executable, str(ROOT / "code" / filename)],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        (checks / (Path(filename).stem + ".log")).write_text(result.stdout)
        print(result.stdout, end="", flush=True)
        results.append({"script": filename, "exit_code": result.returncode})
        if result.returncode:
            raise SystemExit(result.returncode)
    summary = {"status": "PASS", "utc": datetime.now(timezone.utc).isoformat(),
               "results": results,
               "scope": "Finite checks only; imported asymptotic source theorems are assumed."}
    (checks / "last_run.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
