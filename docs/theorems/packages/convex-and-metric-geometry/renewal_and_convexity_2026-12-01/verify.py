#!/usr/bin/env python3
"""Run the included finite exact and numerical diagnostics, not a proof checker."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main() -> None:
    commands = [
        [sys.executable, str(ROOT / "probability/verify_renewal.py"),
         "--output", str(ROOT / "probability/verification/renewal_checks.json")],
        [sys.executable, str(ROOT / "convexity/verify_convex_stability.py"),
         "--output", str(ROOT / "convexity/verification")],
    ]
    for command in commands:
        subprocess.run(command, cwd=ROOT, check=True)
    print("All supplied finite diagnostics passed. Analytic proofs are in the manuscripts.")


if __name__ == "__main__":
    main()
