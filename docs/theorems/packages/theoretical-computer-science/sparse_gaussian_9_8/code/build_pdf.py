#!/usr/bin/env python3
"""Compile the actual LaTeX manuscript, including incomplete offline TeX installs.

Only Python's standard library and an installed pdfTeX/LaTeX tree are required.
Temporary format/font-map repairs stay outside the research package.
"""
from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def lookup(name: str) -> Path | None:
    result = subprocess.run(
        ["kpsewhich", name], text=True, capture_output=True, check=False
    )
    value = result.stdout.strip()
    return Path(value) if value and Path(value).is_file() else None


def checked(command: list[str], *, env: dict[str, str], stage: str,
            cwd: Path = ROOT) -> None:
    result = subprocess.run(
        command, cwd=cwd, env=env, text=True, capture_output=True, check=False
    )
    if result.returncode:
        print(result.stdout[-12000:])
        print(result.stderr[-4000:])
        raise SystemExit(f"LaTeX build failed during {stage} (see paper.log).")


def main() -> None:
    for program in ("pdftex", "kpsewhich"):
        if shutil.which(program) is None:
            raise SystemExit(f"Required program not found: {program}")
    env = os.environ.copy()
    with tempfile.TemporaryDirectory(prefix="sparse-determinant-tex-") as raw:
        work = Path(raw)
        fmt = lookup("pdflatex.fmt")
        if fmt is None:
            ini = lookup("pdflatex.ini")
            if ini is None:
                raise SystemExit("Install the LaTeX base files: pdflatex.ini is missing.")
            checked(
                ["pdftex", "-ini", "-etex", "-interaction=nonstopmode",
                 "-halt-on-error", "-jobname=pdflatex",
                 f"-output-directory={work}", str(ini)],
                env=env, stage="offline format generation", cwd=work,
            )
            fmt = work / "pdflatex.fmt"

        if lookup("pdftex.map") is None:
            names = ("lm.map", "cm.map", "cmextra.map", "latxfont.map",
                     "symbols.map", "euler.map", "cyrillic.map")
            maps = [p for name in names if (p := lookup(name)) is not None]
            if not maps:
                raise SystemExit("No scalable-font map files are installed.")
            seen: set[str] = set()
            lines: list[str] = []
            for path in maps:
                for line in path.read_text().splitlines():
                    line = line.strip()
                    if not line or line.startswith("%"):
                        continue
                    font = line.split()[0]
                    if font not in seen:
                        seen.add(font)
                        lines.append(line)
            (work / "pdftex.map").write_text("\n".join(lines) + "\n")
            env["TEXFONTMAPS"] = str(work) + "//:" + env.get("TEXFONTMAPS", "")

        command = ["pdftex", f"-fmt={fmt}", "-interaction=nonstopmode",
                   "-halt-on-error", "-file-line-error", "paper.tex"]
        for number in range(1, 4):
            checked(command, env=env, stage=f"manuscript pass {number}/3")

    log = (ROOT / "paper.log").read_text(errors="replace")
    for marker in ("undefined references", "undefined citations",
                   "There were undefined references", "Overfull "):
        if marker in log:
            print(f"Review paper.log: {marker}")
    output = ROOT / "paper.pdf"
    print(f"Compiled {output.name}: {output.stat().st_size:,} bytes.")


if __name__ == "__main__":
    main()
