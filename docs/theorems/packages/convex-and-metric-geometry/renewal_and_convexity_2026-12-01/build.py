#!/usr/bin/env python3
"""Compile both self-contained manuscripts; no network access is needed.

Use an installed TeX Live/MiKTeX pdflatex. A local bootstrap is available
for Debian-style TeX Live installations whose generated format/database
files are missing. All bootstrap outputs stay in _build; system files
are never modified.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "_build"
PAPERS = [ROOT / "probability/renewal_small_balls.tex",
          ROOT / "convexity/convex_inverse_stability.tex"]


def probe(name: str, env: dict[str, str]) -> str:
    if not shutil.which("kpsewhich"):
        return ""
    result = subprocess.run(["kpsewhich", name], env=env,
                            text=True, capture_output=True)
    return result.stdout.strip() if result.returncode == 0 else ""


def prepare_tex() -> tuple[dict[str, str], list[str]]:
    env = os.environ.copy()
    if not shutil.which("pdflatex"):
        raise SystemExit("Install a LaTeX distribution providing pdflatex.")
    if probe("pdflatex.fmt", env) and probe("article.cls", env):
        return env, []
    tex_roots = [Path("/usr/share/texlive/texmf-dist"),
                 Path("/usr/share/texmf")]
    if not tex_roots[0].is_dir():
        raise SystemExit("The local pdflatex format is missing. Repair the LaTeX installation.")
    env["TEXMF"] = "{" + ",".join(str(p) for p in tex_roots if p.is_dir()) + "}"
    formats = BUILD / "texfmt"
    formats.mkdir(parents=True, exist_ok=True)
    format_file = formats / "pdflatex.fmt"
    if not format_file.exists():
        init = subprocess.run([
            "pdftex", "-ini", "-etex", "-jobname=pdflatex",
            "-progname=pdflatex", "-interaction=nonstopmode",
            "-halt-on-error", "-output-directory=" + str(formats),
            "pdflatex.ini"], cwd=formats, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (BUILD / "format_build.log").write_text(init.stdout)
        if init.returncode:
            raise SystemExit("LaTeX format bootstrap failed; inspect _build/format_build.log.")
    maps = [probe(n, env) for n in ("lm.map", "cm.map", "cmextra.map", "symbols.map")]
    if not all(maps):
        raise SystemExit("Missing standard Latin Modern/AMS font maps.")
    (formats / "pdftex.map").write_text("\n".join(Path(p).read_text() for p in maps))
    env["TEXFONTMAPS"] = str(formats) + "//:" + env.get("TEXFONTMAPS", "")
    return env, ["-fmt=" + str(format_file)]


def main() -> None:
    BUILD.mkdir(exist_ok=True)
    env, extra = prepare_tex()
    receipts = []
    for paper in PAPERS:
        if not paper.exists():
            raise SystemExit(f"Missing manuscript: {paper}")
        print(f"Compiling {paper.relative_to(ROOT)}", flush=True)
        for run in range(1, 4):
            result = subprocess.run([
                "pdflatex", *extra, "-halt-on-error",
                "-interaction=nonstopmode", paper.name],
                cwd=paper.parent, env=env, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            (BUILD / f"{paper.stem}_pass{run}.log").write_text(result.stdout)
            if result.returncode:
                raise SystemExit(result.stdout[-6000:])
        log = paper.with_suffix(".log").read_text(errors="replace")
        warnings = [line for line in log.splitlines()
                    if "Overfull" in line or "undefined" in line.lower()]
        pdf = paper.with_suffix(".pdf")
        receipts.append({"source": str(paper.relative_to(ROOT)),
                         "pdf": str(pdf.relative_to(ROOT)),
                         "bytes": pdf.stat().st_size,
                         "layout_or_reference_warnings": warnings})
    out = ROOT / "provenance"
    out.mkdir(exist_ok=True)
    (out / "build_receipt.json").write_text(json.dumps(receipts, indent=2) + "\n")
    print(json.dumps(receipts, indent=2))


if __name__ == "__main__":
    main()
