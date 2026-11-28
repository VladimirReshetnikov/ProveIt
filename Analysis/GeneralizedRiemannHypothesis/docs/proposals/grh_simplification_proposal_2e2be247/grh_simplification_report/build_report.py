#!/usr/bin/env python3
"""Build the PDF with three pdflatex passes; no external data is downloaded."""
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def main():
    if not shutil.which("pdflatex"):
        raise SystemExit("pdflatex is required; install a standard TeX distribution.")
    for pass_number in (1, 2, 3):
        result = subprocess.run(["pdflatex", "-halt-on-error", "-interaction=nonstopmode", "report.tex"],
                                cwd=ROOT, capture_output=True, text=True)
        if result.returncode:
            print(result.stdout[-15000:], file=sys.stderr)
            print(result.stderr, file=sys.stderr)
            raise SystemExit(result.returncode)
        print(f"LaTeX pass {pass_number}: success", flush=True)
    log = (ROOT / "report.log").read_text()
    print(f"PDF: {ROOT / 'report.pdf'}")
    print(f"Overfull box warnings: {log.count('Overfull')}")

if __name__ == "__main__":
    main()
