#!/usr/bin/env python3
"""Reproduce the checks, figures, and PDFs in this research archive.

Requires Python 3.10+, numpy, scipy, matplotlib, and a standard pdflatex
installation.  No network access or shell escape is used by this script.
Numerical checks are consistency checks; the proofs are in the manuscripts.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
DOCUMENTS = (
    ROOT / "overview.tex",
    ROOT / "papers" / "intermittency_collision.tex",
    ROOT / "papers" / "noise_hierarchy.tex",
)


def run_checks() -> None:
    for name in ("verify_noise.py", "verify_intermittency.py"):
        subprocess.run([sys.executable, str(ROOT / "code" / name)],
                       cwd=ROOT, check=True)


def compile_document(source: Path) -> dict:
    engine = shutil.which("pdflatex")
    if not engine:
        raise RuntimeError("pdflatex is not installed; use --checks-only or install LaTeX.")
    with tempfile.TemporaryDirectory(prefix="proveit-latex-") as scratch:
        for pass_no in range(1, 4):
            result = subprocess.run(
                [engine, "-interaction=nonstopmode", "-halt-on-error",
                 "-file-line-error", "-no-shell-escape",
                 f"-output-directory={scratch}", source.name],
                cwd=source.parent, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if result.returncode:
                failure = ROOT / "results" / f"{source.stem}_build_failure.txt"
                failure.parent.mkdir(exist_ok=True)
                failure.write_text(result.stdout)
                raise RuntimeError(
                    f"LaTeX pass {pass_no} failed for {source.name}; see {failure}."
                )
        log = (Path(scratch) / source.with_suffix(".log").name).read_text()
        fatal = (r"Overfull \\hbox", r"Overfull \\vbox",
                 r"There were undefined references", r"Reference .* undefined",
                 r"Citation .* undefined", r"Label\(s\) may have changed")
        if any(re.search(pattern, log) for pattern in fatal):
            failure = ROOT / "results" / f"{source.stem}_build_failure.txt"
            failure.write_text(log)
            raise RuntimeError(f"Unresolved layout/reference warning; see {failure}.")
        pdf = Path(scratch) / source.with_suffix(".pdf").name
        destination = source.with_suffix(".pdf")
        shutil.copy2(pdf, destination)
        # The epstopdf package can warn that shell escape is disabled.  All
        # included figures are already PDFs, so no conversion is required.
        warnings = [line for line in log.splitlines() if "Warning" in line]
        record = {"source": str(source.relative_to(ROOT)),
                  "pdf": str(destination.relative_to(ROOT)),
                  "bytes": destination.stat().st_size,
                  "latex_passes": 3, "layout_and_references": "PASS",
                  "warnings": warnings}
        print(f"PASS: compiled {record['pdf']} ({record['bytes']:,} bytes)")
        return record


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--checks-only", action="store_true",
                      help="run the algebraic/numerical checks and generate figures")
    mode.add_argument("--pdfs-only", action="store_true",
                      help="compile PDFs using the existing figures")
    args = parser.parse_args()
    if not args.pdfs_only:
        run_checks()
    if not args.checks_only:
        report = [compile_document(path) for path in DOCUMENTS]
        (ROOT / "results" / "build_report.json").write_text(
            json.dumps({"documents": report}, indent=2) + "\n"
        )


if __name__ == "__main__":
    main()
