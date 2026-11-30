"""Replay the finite artifacts, including the unmodified native proof checker."""
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CASES = (
    "native/replay.py",
    "code/endpoint_checks.py",
    "code/polynomial_rectangle.py",
    "code/cyclotomic_margin.py",
    "code/twist_budget.py",
    "code/window_bounds.py",
    "code/disk/attachment_evaluator.py",
    "code/disk/disk_certificate.py",
    "code/disk/mesh_witness.py",
    "code/twist_precision.py",
    "code/translate_trace.py",
)
for name in CASES:
    print(f"\n{name}", flush=True)
    path = ROOT / name
    subprocess.run([sys.executable, path.name], cwd=path.parent, check=True,
                   env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
print("\nAll finite replays passed.")
