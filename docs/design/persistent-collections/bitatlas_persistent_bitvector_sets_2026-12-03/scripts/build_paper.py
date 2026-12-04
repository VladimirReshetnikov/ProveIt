#!/usr/bin/env python3
"""Compile the delivered LaTeX source with an available standard engine."""
from pathlib import Path
import shutil
import subprocess

paper = Path(__file__).resolve().parents[1] / "paper"
if shutil.which("tectonic"):
    commands = [["tectonic", "--keep-logs", "bitatlas.tex"]]
elif shutil.which("latexmk"):
    commands = [["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", "bitatlas.tex"]]
elif shutil.which("pdflatex"):
    command = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "bitatlas.tex"]
    commands = [command, command]
else:
    raise SystemExit("Install Tectonic or a LaTeX distribution to compile the paper.")
for command in commands:
    subprocess.run(command, cwd=paper, check=True)
pdf = paper / "bitatlas.pdf"
if not pdf.is_file() or not pdf.read_bytes().startswith(b"%PDF"):
    raise SystemExit("The LaTeX engine did not produce a PDF.")
print(f"Compiled {pdf.name} ({pdf.stat().st_size:,} bytes)")
