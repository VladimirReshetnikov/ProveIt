#!/usr/bin/env python3
"""Rebuild the documents and supporting checks in this research archive.

Run `python3 build.py --help` for the available targets. No shell is used.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PAPERS = ROOT / "papers"
DOCUMENTS = (
    (PAPERS / "critical_collisions", "paper.tex"),
    (PAPERS / "rank_fluctuations", "paper.tex"),
    (PAPERS / "odd_trace_bounds", "paper.tex"),
    (ROOT, "overview.tex"),
)


def run(command: list[str], cwd: Path) -> None:
    print(f"[{cwd.relative_to(ROOT) or '.'}] {' '.join(command)}", flush=True)
    environment = os.environ.copy()
    environment.setdefault("MPLBACKEND", "Agg")
    subprocess.run(command, cwd=cwd, env=environment, check=True)


def run_script(paper: str, script: str) -> None:
    run([sys.executable, str(PAPERS / paper / "code" / script)], PAPERS / paper)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdfs", action="store_true", help="compile the four PDFs")
    parser.add_argument("--checks", action="store_true", help="run all supporting checks")
    parser.add_argument("--figures", action="store_true", help="regenerate both papers' figures")
    parser.add_argument("--all", action="store_true", help="run checks, figures, and PDF builds")
    parser.add_argument("--latex", default="pdflatex", help="LaTeX executable (default: pdflatex)")
    args = parser.parse_args()
    if sys.version_info < (3, 10):
        parser.error("Python 3.10 or newer is required.")
    if not (args.pdfs or args.checks or args.figures or args.all):
        args.pdfs = True
    checks = args.checks or args.all
    figures = args.figures or args.all
    pdfs = args.pdfs or args.all

    if checks:
        run_script("rank_fluctuations", "verify.py")
        run_script("odd_trace_bounds", "verify_exact.py")
    if checks or figures:
        # This script intentionally performs checks and regenerates its plots.
        run_script("critical_collisions", "verify_and_plot.py")
    if figures:
        run_script("rank_fluctuations", "plot_laws.py")
    if pdfs:
        engine = shutil.which(args.latex)
        if engine is None:
            parser.error(f"Cannot find {args.latex!r}; install a complete TeX distribution.")
        for directory, filename in DOCUMENTS:
            for _ in range(2):
                run([engine, "-interaction=nonstopmode", "-halt-on-error", filename], directory)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode) from error
