#!/usr/bin/env python3
"""Build the manuscript with Tectonic or a working latexmk installation."""
from pathlib import Path
import os
import shutil
import subprocess

root = Path(__file__).resolve().parents[1]
tectonic = shutil.which("tectonic")
runtime = os.environ.get("CODEX_PRIMARY_RUNTIME_ROOT")
if not tectonic and runtime:
    candidate = Path(runtime) / "dependencies/bin/override/tectonic"
    if candidate.is_file():
        tectonic = str(candidate)
if tectonic:
    command = [tectonic, "--keep-logs", "paper.tex"]
else:
    latexmk = shutil.which("latexmk")
    if not latexmk:
        raise SystemExit("Install Tectonic or a complete TeX distribution with latexmk.")
    command = [latexmk, "-pdf", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"]
subprocess.run(command, cwd=root, check=True)
print(root / "paper.pdf")
