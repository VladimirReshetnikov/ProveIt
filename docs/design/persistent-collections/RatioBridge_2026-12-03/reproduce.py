#!/usr/bin/env python3
"""Reproduce all checks, measurements, figures and the compiled manuscript."""
from pathlib import Path
import argparse
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true", help="Use smaller measurement sizes")
    parser.add_argument("--skip-pdf", action="store_true", help="Do not compile LaTeX")
    args = parser.parse_args()
    subprocess.run([sys.executable, str(ROOT / "code/verify.py")], cwd=ROOT, check=True)
    command = [sys.executable, str(ROOT / "code/experiments.py")]
    if args.quick:
        command.append("--quick")
    subprocess.run(command, cwd=ROOT, check=True)
    subprocess.run([sys.executable, str(ROOT / "code/make_figures.py")], cwd=ROOT, check=True)
    if not args.skip_pdf:
        subprocess.run([sys.executable, str(ROOT / "code/compile_paper.py")], cwd=ROOT, check=True)
    print("Reproduction completed successfully.")


if __name__ == "__main__":
    main()
