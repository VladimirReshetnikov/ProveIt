#!/usr/bin/env python3
"""Run the finite reference checks; these are not a formal proof checker."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
for filename in (
    "check_minor_jet.py",
    "check_logdet_approximation.py",
    "verify_attention.py",
):
    print(f"Running {filename}", flush=True)
    subprocess.run([sys.executable, str(root / "verification" / filename)], check=True)
print("All finite reference checks passed.")
