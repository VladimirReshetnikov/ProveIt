#!/usr/bin/env python3
"""Compile a LaTeX source with installed pdfLaTeX only.

On a configured TeX Live installation this is a normal multi-pass build.
If Debian's format/font-map links are absent but the installed source trees
remain available, construct a format and a small font map in a local cache.
No package downloads or system-directory writes are performed.

Usage:
  python3 build_pdf.py paper.tex --passes 3
  python3 build_pdf.py /path/paper.tex --cache-dir /path/local-tex-cache
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def locate(name: str, env: dict[str, str]) -> str | None:
    result = subprocess.run(
        ["kpsewhich", name], env=env, text=True, capture_output=True
    )
    path = result.stdout.strip()
    return path if result.returncode == 0 and path and Path(path).is_file() else None


def run_logged(command: list[str], cwd: Path, env: dict[str, str], log: Path) -> None:
    with log.open("w", encoding="utf-8") as out:
        process = subprocess.run(command, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)
    if process.returncode:
        tail = "\n".join(log.read_text(errors="replace").splitlines()[-45:])
        raise RuntimeError(f"Build command failed; log: {log}\n{tail}")


def local_environment(cache: Path, env: dict[str, str]) -> dict[str, str]:
    roots = [p for p in (
        Path("/usr/share/texlive/texmf-dist"), Path("/usr/share/texmf")
    ) if p.is_dir()]
    if not roots:
        raise RuntimeError("TeX Live is unconfigured and no installed source trees were found.")
    cache.mkdir(parents=True, exist_ok=True)
    result = dict(env)
    # No !! prefixes: read the installed trees even when the ls-R links are broken.
    result["TEXMF"] = "{" + ",".join(map(str, roots)) + "}"
    result["TEXFORMATS"] = str(cache) + ":"
    result["TEXFONTMAPS"] = str(cache) + ":" + ":".join(
        str(p / "fonts" / "map") + "//" for p in roots
    ) + ":"
    result["TEXMFVAR"] = str(cache / "var")
    result["TEXMFCONFIG"] = str(cache / "config")
    result["VARTEXFONTS"] = str(cache / "fonts")

    if not locate("article.cls", result):
        raise RuntimeError("The installed TeX trees do not contain article.cls.")

    if not (cache / "pdftex.map").is_file():
        names = ["cm.map", "cmextra.map", "symbols.map", "latxfont.map", "euler.map", "lm.map", "rsfs.map"]
        seen: set[str] = set()
        lines: list[str] = []
        for name in names:
            source = locate(name, result)
            if not source:
                if name in {"cm.map", "symbols.map", "lm.map"}:
                    raise RuntimeError(f"Required installed font map missing: {name}")
                continue
            for raw in Path(source).read_text().splitlines():
                line = raw.strip()
                if not line or line.startswith(("%", "#")):
                    continue
                key = line.split()[0]
                if key not in seen:
                    seen.add(key)
                    lines.append(line)
        (cache / "pdftex.map").write_text("\n".join(lines) + "\n")

    if not (cache / "pdflatex.fmt").is_file():
        print("Generating a local pdfLaTeX format from installed files...", flush=True)
        run_logged(
            ["pdftex", "-ini", "-etex", "-jobname=pdflatex", "-progname=pdflatex",
             "-interaction=nonstopmode", "-halt-on-error", "pdflatex.ini"],
            cache, result, cache / "format_build.txt",
        )
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--passes", type=int, default=3)
    parser.add_argument("--cache-dir", type=Path)
    args = parser.parse_args()
    source = args.source.resolve(strict=True)
    if source.suffix != ".tex" or args.passes < 1:
        parser.error("source must be a .tex file and passes must be positive")
    for binary in ("pdflatex", "pdftex", "kpsewhich"):
        if not shutil.which(binary):
            raise RuntimeError(f"Required TeX Live executable missing: {binary}")
    cache = (args.cache_dir or (source.parent / "build" / "tex-runtime")).resolve()
    cache.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    configured = all(locate(name, env) for name in ("article.cls", "pdflatex.fmt", "pdftex.map"))
    if not configured:
        env = local_environment(cache, env)
    for i in range(1, args.passes + 1):
        print(f"pdfLaTeX pass {i}/{args.passes}: {source.name}", flush=True)
        run_logged(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", source.name],
            source.parent, env, cache / f"{source.stem}_pass_{i}.txt",
        )
    pdf = source.with_suffix(".pdf")
    if not pdf.is_file() or pdf.stat().st_size == 0:
        raise RuntimeError("pdfLaTeX exited without a nonempty PDF")
    print(json.dumps({"pdf": str(pdf), "bytes": pdf.stat().st_size,
                      "passes": args.passes, "local_tex_fallback": not configured}))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        raise SystemExit(1)
