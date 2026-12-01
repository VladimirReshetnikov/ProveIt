#!/usr/bin/env python3
"""Build the paper offline using a configured or source-only TeX Live.

Usage: python3 build_pdf.py
No source theorem is downloaded or built. Intermediate TeX formats are
created in a temporary directory when the local format database is absent.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
STEM = "normalization_complexity"


def run(command, cwd, env, log):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log.write_text(result.stdout)
    if result.returncode:
        raise RuntimeError(f"Command failed: {command}\n{result.stdout[-12000:]}")
    return result.stdout


def make_environment(cache):
    env = os.environ.copy()
    configured = subprocess.run(["kpsewhich", "pdflatex.fmt"],
        capture_output=True, text=True)
    if configured.returncode == 0 and configured.stdout.strip():
        return env, "configured TeX Live"
    trees = [Path("/usr/share/texlive/texmf-dist"), Path("/usr/share/texmf")]
    if not (trees[0]/"tex/latex/base/latex.ltx").is_file():
        raise RuntimeError("Install TeX Live, including AMS, Latin Modern and BibTeX")
    locations = {
        "TEXINPUTS": "tex", "TFMFONTS": "fonts/tfm",
        "T1FONTS": "fonts/type1", "ENCFONTS": "fonts/enc",
        "VFFONTS": "fonts/vf", "TEXFONTMAPS": "fonts/map",
        "BSTINPUTS": "bibtex/bst", "BIBINPUTS": "bibtex/bib",
    }
    for key, part in locations.items():
        folders = [str(tree/part)+"//" for tree in trees if (tree/part).exists()]
        env[key] = ".:"+":".join(folders)+":"
    env["BIBINPUTS"] = str(ROOT)+"//:"+env["BIBINPUTS"]
    env["TEXFORMATS"] = str(cache)+":"
    env["TEXFONTMAPS"] = str(cache)+":"+env["TEXFONTMAPS"]
    maps = [trees[1]/"fonts/map/dvips/lm/lm.map"]
    maps += [trees[0]/"fonts/map/dvips/amsfonts"/name
             for name in ("cm.map", "cmextra.map", "latxfont.map", "symbols.map")]
    (cache/"pdftex.map").write_text("\n".join(p.read_text() for p in maps if p.exists()))
    run(["pdftex", "-ini", "-etex", "-interaction=nonstopmode", "-halt-on-error",
         "-jobname=pdflatex", "-progname=pdflatex", r"\input pdflatex.ini"],
        cache, env, cache/"format.log")
    return env, "temporary format from installed TeX Live sources"


def main():
    for program in ("pdflatex", "pdftex", "bibtex", "kpsewhich"):
        if not shutil.which(program):
            raise RuntimeError(f"Missing required executable: {program}")
    with tempfile.TemporaryDirectory(prefix="normalization_tex_") as temporary:
        cache = Path(temporary)
        env, mode = make_environment(cache)
        command = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", STEM+".tex"]
        run(command, ROOT, env, cache/"pass1.log")
        run(["bibtex", STEM], ROOT, env, cache/"bibtex.log")
        run(command, ROOT, env, cache/"pass2.log")
        final = run(command, ROOT, env, cache/"pass3.log")
        warnings = [line for line in final.splitlines()
                    if "Warning:" in line or "Overfull" in line or "Underfull" in line]
        match = re.search(r"Output written on .*?\((\d+) pages?, (\d+) bytes\)",
                          final, re.DOTALL)
        report = {"source": STEM+".tex", "pdf": STEM+".pdf",
                  "runtime": mode, "latex_passes": 3, "bibtex_runs": 1,
                  "pages": int(match.group(1)) if match else None,
                  "bytes": (ROOT/(STEM+".pdf")).stat().st_size,
                  "warnings": warnings}
        (ROOT/"evidence").mkdir(exist_ok=True)
        (ROOT/"evidence/pdf_build_report.json").write_text(json.dumps(report, indent=2)+"\n")
        (ROOT/"evidence/latex_build.log").write_text(final)
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
