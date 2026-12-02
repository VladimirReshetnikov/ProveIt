#!/usr/bin/env python3
"""Compile LaTeX against installed TeX trees, without a system ls-R database.

Usage:
    python3 research/build_tex_local.py research/convex_companion.tex
    python3 research/build_tex_local.py path/to/paper.tex path/to/output

The source should load lmodern after fontenc when using T1 encoding.
This helper does not change the document or install anything system-wide.
Its only generated runtime files are next to this script in tex-runtime/.
"""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys


def run(command: list[str], *, env: dict[str, str], cwd: Path, log: Path) -> None:
    result = subprocess.run(
        command, cwd=cwd, env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    log.write_text(result.stdout, encoding="utf-8")
    if result.returncode:
        print(result.stdout[-12000:], file=sys.stderr)
        raise SystemExit(result.returncode)


def main() -> None:
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    source = Path(sys.argv[1]).resolve(strict=True)
    output = Path(sys.argv[2]).resolve() if len(sys.argv) == 3 else source.parent
    output.mkdir(parents=True, exist_ok=True)
    runtime = Path(os.environ.get("PROVEIT_TEX_RUNTIME", str(Path(__file__).resolve().parent / "tex-runtime"))).resolve()
    runtime.mkdir(parents=True, exist_ok=True)
    texlive = Path("/usr/share/texlive/texmf-dist")
    texmf = Path("/usr/share/texmf")
    for tree in (texlive, texmf):
        if not tree.is_dir():
            raise SystemExit(f"Required installed TeX tree not found: {tree}")
    env = os.environ.copy()
    # Omit !! prefixes: missing ls-R indexes then permit direct file searching.
    env["TEXMF"] = "{" + str(texmf) + "," + str(texlive) + "}"
    env["TEXFONTMAPS"] = str(runtime) + "//:"
    env["TEXMFVAR"] = str(runtime / "var")
    env["TEXMFCONFIG"] = str(runtime / "config")
    maps = [
        texlive / "fonts/map/dvips/amsfonts" / name
        for name in ("cm.map", "cmextra.map", "symbols.map", "latxfont.map")
    ] + [texmf / "fonts/map/dvips/lm/lm.map"]
    (runtime / "pdftex.map").write_text(
        "\n".join(path.read_text(encoding="utf-8") for path in maps),
        encoding="utf-8",
    )
    fmt = runtime / "pdflatex.fmt"
    if not fmt.exists():
        run(
            [
                "pdftex", "-ini", "-etex", "-interaction=nonstopmode",
                "-halt-on-error", "-jobname=pdflatex", "-progname=pdflatex",
                "-output-directory=" + str(runtime), "pdflatex.ini",
            ],
            env=env, cwd=runtime, log=runtime / "format-build.stdout",
        )
    command = [
        "pdflatex", "-fmt=" + str(fmt), "-halt-on-error",
        "-interaction=nonstopmode", "-file-line-error",
        "-output-directory=" + str(output), source.name,
    ]
    for pass_number in (1, 2):
        run(
            command, env=env, cwd=source.parent,
            log=runtime / f"{source.stem}.pass{pass_number}.stdout",
        )
    pdf = output / (source.stem + ".pdf")
    if not pdf.is_file() or pdf.stat().st_size < 1000:
        raise SystemExit("Compilation did not produce a substantial PDF.")
    log_text = (output / (source.stem + ".log")).read_text(errors="replace")
    unresolved = "There were undefined references" in log_text
    if unresolved:
        raise SystemExit("PDF was generated but references remain unresolved.")
    print(pdf)
    print(f"{pdf.stat().st_size:,} bytes; two passes completed.")


if __name__ == "__main__":
    main()
