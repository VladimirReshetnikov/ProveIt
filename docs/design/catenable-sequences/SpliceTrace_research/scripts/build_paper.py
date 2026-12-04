#!/usr/bin/env python3
"""Build the actual LaTeX paper twice, using locally available resources.

A configured pdfLaTeX installation is preferred. If its format is missing,
the script can use Tectonic with an already cached bundle. Tectonic is run
with --only-cached: this script neither downloads TeX resources nor modifies
the system TeX installation. A few conventional local Latin Modern font
directories are offered as optional search paths when they exist.

Usage: python3 scripts/build_paper.py [--engine auto|pdflatex|tectonic]
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"


def tectonic_path() -> str | None:
    executable = shutil.which("tectonic")
    if executable:
        return executable
    runtime = os.environ.get("CODEX_PRIMARY_RUNTIME_ROOT")
    if runtime:
        executable_path = Path(runtime) / "dependencies/native/tectonic/tectonic"
        if executable_path.is_file():
            return str(executable_path)
    return None


def pdflatex_has_format() -> bool:
    if not shutil.which("pdflatex") or not shutil.which("kpsewhich"):
        return False
    result = subprocess.run(
        ["kpsewhich", "pdflatex.fmt"], capture_output=True, text=True, cwd=PAPER
    )
    return result.returncode == 0 and bool(result.stdout.strip())


def local_font_directories() -> list[Path]:
    directories: list[Path] = []
    for tree in (Path("/usr/share/texmf"), Path("/usr/share/texlive/texmf-dist")):
        for kind in ("tfm", "type1"):
            directory = tree / "fonts" / kind / "public" / "lm"
            if directory.is_dir():
                directories.append(directory)
    return directories


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", choices=("auto", "pdflatex", "tectonic"),
                        default="auto")
    args = parser.parse_args()
    tectonic = tectonic_path()
    engine = args.engine
    if engine == "auto":
        if pdflatex_has_format():
            engine = "pdflatex"
        elif tectonic:
            engine = "tectonic"
        else:
            # A normal TeX installation may generate a missing format itself.
            engine = "pdflatex"
    if engine == "pdflatex":
        executable = shutil.which("pdflatex")
        if not executable:
            parser.error("install a configured TeX Live/MiKTeX, or cached Tectonic")
        command = [executable, "-interaction=nonstopmode", "-halt-on-error",
                   "-file-line-error", "splicetrace.tex"]
        commands = [command, command]
    else:
        if not tectonic:
            parser.error("Tectonic was not found; install it with a local bundle/cache")
        command = [tectonic, "--only-cached", "--keep-logs", "--keep-intermediates",
                   "--reruns", "1"]
        for directory in local_font_directories():
            command.extend(["-Z", f"search-path={directory}"])
        command.append("splicetrace.tex")
        commands = [command]

    logs: list[str] = []
    print(f"Building splicetrace.tex with {engine}; two LaTeX passes.")
    for command in commands:
        result = subprocess.run(command, cwd=PAPER, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        logs.append(result.stdout)
        (PAPER / "build-output.log").write_text("\n".join(logs), encoding="utf-8")
        for line in result.stdout.splitlines():
            # Fontconfig can emit hundreds of harmless host-path notices.
            if line.startswith("warning: accessing absolute path"):
                continue
            if (engine == "tectonic" or "Warning" in line or "Overfull" in line
                    or "Underfull" in line or line.startswith("!")):
                print(line)
        if result.returncode:
            print("Build failed; see paper/build-output.log and paper/splicetrace.log.",
                  file=sys.stderr)
            return result.returncode
    pdf = PAPER / "splicetrace.pdf"
    if not pdf.is_file() or pdf.stat().st_size == 0:
        print("TeX did not create a nonempty PDF.", file=sys.stderr)
        return 1
    print(f"Built {pdf.relative_to(ROOT)} ({pdf.stat().st_size:,} bytes).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
