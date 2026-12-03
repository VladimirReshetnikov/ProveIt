#!/usr/bin/env python3
"""Run the finite checks and, optionally, rebuild the two manuscripts."""
from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PAPERS = ("linear_hash_connectivity", "inverse_assignment_inference")


def run(command: list[str]) -> None:
    print("Running:", " ".join(command), flush=True)
    subprocess.run(command, cwd=ROOT, check=True)


def build_pdfs() -> None:
    if engine := shutil.which("tectonic"):
        for paper in PAPERS:
            run([engine, "--keep-logs", paper + ".tex"])
    elif engine := shutil.which("latexmk"):
        for paper in PAPERS:
            run([engine, "-pdf", "-interaction=nonstopmode", "-halt-on-error", paper + ".tex"])
    elif engine := shutil.which("pdflatex"):
        for paper in PAPERS:
            for _ in range(3):
                run([engine, "-interaction=nonstopmode", "-halt-on-error", paper + ".tex"])
    else:
        raise SystemExit("Install Tectonic or a working LaTeX distribution to rebuild PDFs.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="also rebuild both PDFs")
    parser.add_argument("--skip-checks", action="store_true", help="skip the finite verification programs")
    args = parser.parse_args()
    if not args.skip_checks:
        for script in ("check_connectivity.py", "verify_inverse_inference.py"):
            run([sys.executable, "-B", str(ROOT / "code" / script)])
    if args.pdf:
        build_pdfs()
    print("Requested checks/builds completed successfully.", flush=True)


if __name__ == "__main__":
    main()
