#!/usr/bin/env python3
"""Compile the included manuscript using local TeX resources only.

Usage: python3 build_paper.py [--engine auto|tectonic|latexmk]
Tectonic is preferred when installed and always runs with --only-cached.
Alternatively, use a complete local TeX Live installation with latexmk.
The included figures and bibliography are sufficient; no test or plot run
is required to compile the paper.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", choices=("auto", "tectonic", "latexmk"), default="auto")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    engine = args.engine
    if engine == "auto":
        engine = "tectonic" if shutil.which("tectonic") else "latexmk"
    if shutil.which(engine) is None:
        parser.error(f"{engine} is not installed; use a local TeX distribution")

    if engine == "tectonic":
        command = ["tectonic", "--only-cached"]
        # These optional local font directories also support minimal offline
        # Tectonic caches on Debian/Ubuntu. Other installations can omit them.
        for folder in (
            "/usr/share/texmf/fonts/tfm/public/lm",
            "/usr/share/texmf/fonts/type1/public/lm",
            "/usr/share/texmf/fonts/enc/dvips/lm",
            "/usr/share/texlive/texmf-dist/fonts/tfm/public/cm",
        ):
            if Path(folder).is_dir():
                command.extend(["-Z", f"search-path={folder}"])
        command.extend(["paper.tex", "--keep-logs"])
    else:
        command = ["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"]

    subprocess.run(command, cwd=root, check=True)
    pdf = root / "paper.pdf"
    if not pdf.is_file() or pdf.stat().st_size == 0:
        raise RuntimeError("The compiler did not produce paper.pdf")
    print(f"Built {pdf.name} ({pdf.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
