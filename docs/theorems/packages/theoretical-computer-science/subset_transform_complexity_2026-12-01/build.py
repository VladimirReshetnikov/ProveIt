#!/usr/bin/env python3
"""Build the manuscript with TeX Live, bootstrapping a missing local format.

No network access or system-wide configuration changes are required.
The .build directory contains disposable formats and build transcripts.
"""
import json
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".build"
BUILD.mkdir(exist_ok=True)
STEM = "subset_transform_complexity"


def locate(name):
    p = subprocess.run(["kpsewhich", name], capture_output=True, text=True)
    return p.stdout.strip() if p.returncode == 0 else ""


def run(command, cwd, transcript):
    p = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
    (BUILD / transcript).write_text(p.stdout + p.stderr)
    if p.returncode:
        raise RuntimeError(f"Build failed; see {BUILD / transcript}")


if not shutil.which("pdftex") or not shutil.which("kpsewhich"):
    raise SystemExit("Install TeX Live with pdfLaTeX and the standard LaTeX packages listed in the manuscript.")

fmt = locate("pdflatex.fmt")
if not fmt:
    fmt = str(BUILD / "pdflatex.fmt")
    if not Path(fmt).exists():
        ini = locate("pdflatex.ini")
        if not ini:
            raise SystemExit("TeX Live is missing pdflatex.ini; install its LaTeX base packages.")
        run(["pdftex", "-ini", "-interaction=nonstopmode", "-halt-on-error", "-jobname=pdflatex", "-progname=pdflatex", "-etex", ini], BUILD, "format_setup.txt")

prefix = ""
if not locate("pdftex.map"):
    for name in ["lm.map", "cm.map", "symbols.map"]:
        if locate(name):
            prefix += r"\pdfmapfile{+" + name + "}"
input_text = prefix + r"\input{" + STEM + ".tex}"
command = ["pdftex", "-fmt=" + fmt, "-progname=pdflatex", "-jobname=" + STEM, "-interaction=nonstopmode", "-halt-on-error", input_text]
for pass_number in range(1, 4):
    run(command, ROOT, f"pass_{pass_number}.txt")
pdf = ROOT / (STEM + ".pdf")
log = (ROOT / (STEM + ".log")).read_text(errors="replace")
report = {"status": "PASS", "pdf": pdf.name, "size_bytes": pdf.stat().st_size, "engine": "pdfTeX / pdfLaTeX", "passes": 3, "undefined_references": "undefined references" in log, "overfull_boxes": log.count("Overfull")}
(ROOT / "verification" / "build_report.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
