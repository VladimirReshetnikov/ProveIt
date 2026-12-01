#!/usr/bin/env python3
"""Rebuild the two PDFs and/or rerun the exact diagnostic programs."""

from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
PAPERS = ("rank_spectra", "divided_differences")


def build_pdfs() -> None:
    executable = shutil.which("pdflatex")
    if executable is None:
        raise SystemExit(
            "pdflatex was not found. Install a LaTeX distribution with the "
            "packages listed in README.md, or use the supplied PDFs."
        )
    paper_dir = ROOT / "papers"
    for name in PAPERS:
        for pass_number in range(1, 4):
            result = subprocess.run(
                [
                    executable,
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    "-file-line-error",
                    "-no-shell-escape",
                    f"{name}.tex",
                ],
                cwd=paper_dir,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            if result.returncode:
                print(result.stdout, file=sys.stderr)
                raise SystemExit(
                    f"Compilation failed for {name}, pass {pass_number}. "
                    f"See papers/{name}.log."
                )
        log = (paper_dir / f"{name}.log").read_text(errors="replace")
        if "undefined references" in log or "There were undefined citations" in log:
            raise SystemExit(f"Unresolved references in papers/{name}.log")
        print(f"Built papers/{name}.pdf")


def verify() -> None:
    directory = ROOT / "verification"
    for script, report in (
        ("verify_rank_spectrum.py", "rank_spectrum_verification.json"),
        ("verify_divided_differences.py", "divided_differences_checks.json"),
    ):
        subprocess.run(
            [sys.executable, str(directory / script), "--output", str(directory / report)],
            cwd=ROOT,
            check=True,
        )
        print(f"Verified {script}; wrote verification/{report}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--verify", action="store_true", help="build PDFs and run checks")
    choices.add_argument("--verify-only", action="store_true", help="run checks without LaTeX")
    args = parser.parse_args()
    if not args.verify_only:
        build_pdfs()
    if args.verify or args.verify_only:
        verify()


if __name__ == "__main__":
    main()
