#!/usr/bin/env python3
"""Check bundled source identity, exact examples and, optionally, fresh Lean builds."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(*args):
    print("$ python3 " + " ".join(args), flush=True)
    subprocess.run([sys.executable, *args], cwd=ROOT, check=True,
                   env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true", help="also run the five Lean 4.32.0 standalone builds")
    opts = ap.parse_args()
    run("provenance/verify_sources.py")
    for path in sorted((ROOT / "checks").glob("*.py")):
        run(str(path.relative_to(ROOT)))
    run("finite/disk_descent.py")
    run("finite/disk_descent.py", "--reference-dir", "witness/upstream",
        "--code", "0", "--eps", "1/4")
    if opts.lean:
        for group in ("native", "filter", "field", "finite", "witness"):
            run(group + "/replay.py")
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    main()
