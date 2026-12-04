#!/usr/bin/env python3
"""Compile the delivered LaTeX source with an available supported engine."""
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
paper = ROOT / "paper"
if shutil.which("tectonic"):
    command = ["tectonic", "--keep-logs", "likelihooddag.tex"]
elif shutil.which("latexmk"):
    command = ["latexmk", "-pdf", "-interaction=nonstopmode",
               "-halt-on-error", "likelihooddag.tex"]
else:
    raise SystemExit("Install Tectonic or a complete LaTeX installation with latexmk.")
subprocess.run(command, cwd=paper, check=True)
output = paper / "likelihooddag.pdf"
if not output.is_file() or output.stat().st_size == 0:
    raise SystemExit("The compiler did not produce the expected PDF.")
print(output)

