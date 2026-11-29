#!/usr/bin/env python3
"""Compile pdfLaTeX offline using the installed TeX trees, with local caches.

This repairs missing filename databases, format files, and generated font maps
without modifying system files. No network access or package installation occurs.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output-directory", type=Path)
    parser.add_argument("--passes", type=int, default=2)
    args = parser.parse_args()
    source = args.source.resolve(strict=True)
    output = (args.output_directory or source.parent).resolve()
    output.mkdir(parents=True, exist_ok=True)
    cache = Path(__file__).resolve().parent
    formats = cache / "formats"
    formats.mkdir(exist_ok=True)
    if not shutil.which("pdflatex") or not shutil.which("pdftex"):
        raise SystemExit("pdfTeX and pdfLaTeX are required.")
    roots = [
        Path("/usr/share/texlive/texmf-dist"),
        Path("/usr/share/texmf"),
        Path("/etc/texmf"),
    ]
    if not all(p.is_dir() for p in roots):
        raise SystemExit("Expected Debian TeX trees are unavailable; use standard pdflatex.")
    env = os.environ.copy()
    # Omitting !! lets kpathsea scan the files, even without system ls-R databases.
    env["TEXMF"] = "{" + ",".join(map(str, roots)) + "}"
    env["TEXFORMATS"] = str(formats) + os.pathsep
    env["TEXFONTMAPS"] = str(cache) + os.pathsep
    maps = [Path("/usr/share/texmf/fonts/map/dvips/lm/lm.map")]
    maps += sorted(Path("/usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts").glob("*.map"))
    (cache / "pdftex.map").write_text(
        "\n".join(path.read_text() for path in maps), encoding="utf-8"
    )
    if not (formats / "pdflatex.fmt").is_file():
        init_cmd = [
            "pdftex", "-ini", "-etex", "-interaction=nonstopmode",
            "-halt-on-error", "-jobname=pdflatex", "-progname=pdflatex",
            "-output-directory=" + str(formats), "pdflatex.ini",
        ]
        with (formats / "format-build.log").open("w") as log:
            subprocess.run(init_cmd, env=env, cwd=cache, stdout=log,
                           stderr=subprocess.STDOUT, check=True)
    for pass_number in range(1, args.passes + 1):
        cmd = [
            "pdflatex", "-interaction=nonstopmode", "-halt-on-error",
            "-file-line-error", "-output-directory=" + str(output), source.name,
        ]
        log_path = output / f"{source.stem}.pass{pass_number}.log"
        with log_path.open("w") as log:
            completed = subprocess.run(cmd, env=env, cwd=source.parent,
                                       stdout=log, stderr=subprocess.STDOUT)
        if completed.returncode:
            print(log_path.read_text()[-10000:])
            raise SystemExit(f"LaTeX failed on pass {pass_number}; see {log_path}")
    result = output / (source.stem + ".pdf")
    print(f"Created {result} ({result.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
