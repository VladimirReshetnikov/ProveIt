"""Rerun all new finite illustrations with the Python standard library."""
from pathlib import Path
import subprocess
import sys

folder = Path(__file__).resolve().parent
for filename in ("arithmetic_examples.py", "check_geometric.py", "spectral_checks.py", "compression_checks.py"):
    print(filename, flush=True)
    subprocess.run([sys.executable, str(folder / filename)], check=True)
