#!/usr/bin/env python3
"""Build the complete paper with Tectonic or a conventional pdflatex setup."""

from pathlib import Path
import argparse
import hashlib
import json
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--engine", choices=("auto", "tectonic", "pdflatex"), default="auto")
args = parser.parse_args()
engine = args.engine
if engine == "auto":
    engine = "tectonic" if shutil.which("tectonic") else "pdflatex"
binary = shutil.which(engine)
if binary is None:
    raise SystemExit("Install Tectonic or pdflatex to rebuild the paper.")
version = subprocess.run([binary, "--version"], text=True, capture_output=True,
                         check=True).stdout.splitlines()[0]
command = ([binary, "--keep-logs", "cohortcut.tex"] if engine == "tectonic" else
           [binary, "-interaction=nonstopmode", "-halt-on-error", "cohortcut.tex"])
with (ROOT / "results" / "build.log").open("w") as log:
    for attempt in range(1 if engine == "tectonic" else 2):
        log.write(f"Compilation pass {attempt + 1}: {engine}\n")
        log.flush()
        subprocess.run(command, cwd=ROOT / "paper", stdout=log,
                       stderr=subprocess.STDOUT, check=True)
pdf = ROOT / "paper" / "cohortcut.pdf"
if not pdf.is_file() or not pdf.read_bytes().startswith(b"%PDF-"):
    raise SystemExit("Compilation did not produce a valid PDF header.")
receipt = {
    "engine": engine,
    "version": version,
    "success": True,
    "source": "paper/cohortcut.tex",
    "output": "paper/cohortcut.pdf",
    "source_sha256": hashlib.sha256((ROOT / "paper" / "cohortcut.tex").read_bytes()).hexdigest(),
    "pdf_sha256": hashlib.sha256(pdf.read_bytes()).hexdigest(),
    "pdf_bytes": pdf.stat().st_size,
}
(ROOT / "results" / "build.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(f"Compiled paper/cohortcut.pdf with {engine} ({pdf.stat().st_size:,} bytes).")
