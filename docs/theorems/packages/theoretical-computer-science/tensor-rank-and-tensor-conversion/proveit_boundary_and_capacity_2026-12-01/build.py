#!/usr/bin/env python3
"""Reproduce the mathematical checks, figures, and PDFs in this archive."""
from pathlib import Path
import argparse
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run_python(relative):
    source = ROOT / relative
    subprocess.run([sys.executable, str(source)], cwd=ROOT, check=True)


def checks():
    run_python("hypergraph_tensors/code/verify.py")
    run_python("spectral_quantiles/code/certify_constants.py")


def figures():
    run_python("spectral_quantiles/code/numerical_checks.py")


def pdf():
    executable = shutil.which("pdflatex")
    if executable is None:
        raise SystemExit("pdfLaTeX is required. Install TeX Live, then rerun.")
    for folder in ("hypergraph_tensors", "spectral_quantiles"):
        for _ in range(3):
            subprocess.run(
                [executable, "-interaction=nonstopmode", "-halt-on-error", "paper.tex"],
                cwd=ROOT / folder,
                check=True,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=("checks", "figures", "pdf", "all"))
    args = parser.parse_args()
    if args.target in ("checks", "all"):
        checks()
    if args.target in ("figures", "all"):
        figures()
    if args.target in ("pdf", "all"):
        pdf()


if __name__ == "__main__":
    main()
