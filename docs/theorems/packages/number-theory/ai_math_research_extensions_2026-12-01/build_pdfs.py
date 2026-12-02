#!/usr/bin/env python3
"""Rebuild both research PDFs using installed TeX Live sources.

Usage: python3 build_pdfs.py [relative/path/to/paper.tex ...]

With no arguments, both included manuscripts are rebuilt. A normal configured
TeX Live installation is used directly. For a minimal Debian installation with
sources but no prebuilt format/font database, the script creates the needed
format and font map in a temporary directory. No network access is required and
no generated TeX format is included in the deliverable.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
DEFAULT_PAPERS = [
    ROOT / "geometry/near_round_undecidability.tex",
    ROOT / "quantum/quantum_lower_bounds.tex",
]


def run(command: list[str], cwd: Path, env: dict[str, str], log: Path) -> str:
    completed = subprocess.run(
        command, cwd=cwd, env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    log.write_text(completed.stdout, encoding="utf-8")
    if completed.returncode:
        print(completed.stdout[-12000:], file=sys.stderr)
        raise RuntimeError(f"Command failed ({completed.returncode}); log: {log}")
    return completed.stdout


def normal_format_available() -> bool:
    if not shutil.which("kpsewhich"):
        return False
    result = subprocess.run(
        ["kpsewhich", "-format=fmt", "pdflatex.fmt"],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
    )
    return result.returncode == 0 and bool(result.stdout.strip())


def make_environment(cache: Path) -> tuple[dict[str, str], str]:
    env = os.environ.copy()
    if normal_format_available():
        return env, "configured TeX Live"
    trees = [Path("/usr/share/texlive/texmf-dist"), Path("/usr/share/texmf")]
    if not (trees[0]/"tex/latex/base/latex.ltx").exists():
        raise RuntimeError("Install TeX Live including LaTeX, Latin Modern, and AMS packages")
    paths = {
        "TEXINPUTS": "tex",
        "TFMFONTS": "fonts/tfm",
        "T1FONTS": "fonts/type1",
        "ENCFONTS": "fonts/enc",
        "VFFONTS": "fonts/vf",
        "TEXFONTMAPS": "fonts/map",
    }
    for variable, subdirectory in paths.items():
        selected = [str(t/subdirectory)+"//" for t in trees if (t/subdirectory).exists()]
        env[variable] = ".:"+":".join(selected)+":"
    env["TEXFORMATS"] = str(cache)+":"
    env["TEXFONTMAPS"] = str(cache)+":"+env["TEXFONTMAPS"]
    map_files = [trees[1]/"fonts/map/dvips/lm/lm.map"]
    map_files += [trees[0]/"fonts/map/dvips/amsfonts"/name for name in
                  ("cm.map", "cmextra.map", "latxfont.map", "symbols.map")]
    (cache/"pdftex.map").write_text(
        "\n".join(p.read_text() for p in map_files if p.exists()), encoding="utf-8"
    )
    run(["pdftex", "-ini", "-etex", "-interaction=nonstopmode", "-halt-on-error",
         "-jobname=pdflatex", "-progname=pdflatex", r"\input pdflatex.ini"],
        cache, env, cache/"format_build.log")
    return env, "temporary format built from installed TeX Live sources"


def main() -> None:
    papers = [Path(arg).resolve() for arg in sys.argv[1:]] if sys.argv[1:] else DEFAULT_PAPERS
    if not shutil.which("pdflatex") or not shutil.which("pdftex"):
        raise RuntimeError("pdflatex and pdftex are required")
    reports = []
    with tempfile.TemporaryDirectory(prefix="research_pdf_build_") as temporary:
        cache = Path(temporary)
        env, runtime = make_environment(cache)
        for paper in papers:
            if not paper.is_file():
                raise FileNotFoundError(paper)
            print(f"Building {paper.relative_to(ROOT)}", flush=True)
            final_output = ""
            for number in range(1, 4):
                final_output = run(
                    ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", paper.name],
                    paper.parent, env, cache/f"{paper.stem}_pass{number}.log",
                )
            warnings = [line for line in final_output.splitlines()
                        if "Warning:" in line or "Overfull" in line or "Underfull" in line]
            match = re.search(r"Output written on .*?\((\d+) pages?, (\d+) bytes\)",
                              final_output, re.DOTALL)
            reports.append({
                "source": str(paper.relative_to(ROOT)),
                "pdf": str(paper.with_suffix(".pdf").relative_to(ROOT)),
                "pages": int(match.group(1)) if match else None,
                "bytes": paper.with_suffix(".pdf").stat().st_size,
                "runtime": runtime,
                "passes": 3,
                "warnings": warnings,
            })
            print(f"Built {paper.with_suffix('.pdf').name}; warnings: {len(warnings)}", flush=True)
    output = ROOT/"pdf_build_report.json"
    output.write_text(json.dumps(reports, indent=2)+"\n", encoding="utf-8")
    print(f"Build report: {output}")


if __name__ == "__main__":
    main()
