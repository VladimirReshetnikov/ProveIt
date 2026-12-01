#!/usr/bin/env python3
"""Build the two research PDFs with pdfLaTeX, without network downloads."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".build"
BUILD.mkdir(exist_ok=True)
NAMES = ("critical_ising_locality", "smooth_volume_complexity")


def run(command, **kwargs):
    return subprocess.run(command, check=True, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, **kwargs)


def main():
    if not shutil.which("pdflatex"):
        raise SystemExit("pdfLaTeX is required; install a standard TeX Live distribution.")
    fmt = os.environ.get("RESEARCH_TEX_FORMAT")
    if not fmt:
        check = subprocess.run(["kpsewhich", "-engine=pdftex", "-progname=pdflatex", "pdflatex.fmt"],
                               text=True, capture_output=True)
        if check.returncode or not check.stdout.strip():
            fmt_path = BUILD / "pdflatex.fmt"
            if not fmt_path.exists():
                command = ["pdftex", "-ini", "-etex", "-jobname=pdflatex", "-progname=pdflatex",
                           "-interaction=nonstopmode", f"-output-directory={BUILD}", "pdflatex.ini"]
                result = run(command, cwd=ROOT)
                (BUILD/"format_build.log").write_text(result.stdout)
            fmt = str(fmt_path)
    report = {"status":"PASS", "engine":"pdfLaTeX", "passes":2, "documents":[]}
    for name in NAMES:
        command = ["pdflatex"]
        if fmt:
            command.append(f"-fmt={fmt}")
        command += [f"-jobname={name}", "-interaction=nonstopmode", "-halt-on-error"]
        # Explicit scalable-font maps also support minimal TeX installations.
        prelude = r"\pdfmapfile{+lm.map}\pdfmapfile{+cm.map}\pdfmapfile{+symbols.map}"
        command += [prelude + "\\input{" + name + ".tex}"]
        for iteration in (1, 2):
            result=run(command, cwd=ROOT)
            (BUILD/f"{name}_pass{iteration}.log").write_text(result.stdout)
        log = (ROOT/f"{name}.log").read_text(errors="replace")
        bad = [line for line in log.splitlines() if "Overfull" in line or "undefined" in line.lower()]
        if bad:
            raise RuntimeError(f"Unresolved layout/reference issues in {name}: " + repr(bad))
        item={"file":name+".pdf", "bytes":(ROOT/f"{name}.pdf").stat().st_size,
              "unresolved_references":0,"overfull_boxes":0}
        if shutil.which("pdfinfo"):
            info=run(["pdfinfo",str(ROOT/f"{name}.pdf")]).stdout
            for line in info.splitlines():
                if line.startswith("Pages:"):
                    item["pages"]=int(line.split(":",1)[1].strip())
        report["documents"].append(item)
    (ROOT/"verification").mkdir(exist_ok=True)
    (ROOT/"verification"/"build_report.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
