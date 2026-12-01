#!/usr/bin/env python3
"""Build paper.tex with installed TeX only, including a missing-cache fallback.

Normal TeX Live/MiKTeX installations use their existing pdflatex format and
font map. An incomplete Debian-style installation can rebuild its format
and map in a temporary directory without network access or system changes.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def find_tex_file(name: str, env: dict[str, str], fmt: str | None = None) -> str:
    command = ["kpsewhich"]
    if fmt:
        command.append(f"-format={fmt}")
    command.append(name)
    result = subprocess.run(command, env=env, text=True, capture_output=True)
    value = result.stdout.strip()
    return value if result.returncode == 0 and Path(value).is_file() else ""


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("source", nargs="?", type=Path,
                        default=Path(__file__).resolve().parent.parent / "paper.tex")
    args = parser.parse_args()
    source = args.source.resolve()
    if not source.is_file():
        raise SystemExit(f"Source not found: {source}")
    if not shutil.which("pdflatex") or not shutil.which("kpsewhich"):
        raise SystemExit("Install a complete TeX distribution providing pdflatex and kpsewhich.")
    env = os.environ.copy()
    logs: list[str] = []

    def run(command: list[str], cwd: Path) -> None:
        result = subprocess.run(command, cwd=cwd, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        logs.append(result.stdout)
        if result.returncode:
            log_path = source.with_suffix(".build.log")
            log_path.write_text("\n".join(logs), encoding="utf-8")
            print("\n".join(result.stdout.splitlines()[-50:]))
            raise SystemExit(f"TeX build failed; complete output: {log_path}")

    with tempfile.TemporaryDirectory(prefix="gram-tex-") as temp_name:
        temp = Path(temp_name)
        normal_format = find_tex_file("pdflatex.fmt", env, "fmt")
        normal_map = find_tex_file("pdftex.map", env)
        if normal_format and normal_map:
            command = ["pdflatex"]
        else:
            if not shutil.which("pdftex"):
                raise SystemExit("A complete pdflatex installation or the pdftex engine is required.")
            roots = [Path(x) for x in
                     ("/usr/share/texlive/texmf-dist", "/usr/share/texmf", "/etc/texmf")
                     if Path(x).is_dir()]
            if not roots:
                raise SystemExit("TeX format/map caches are missing; repair the local TeX installation.")
            # Omitting !! lets kpathsea scan actual files when ls-R databases
            # are absent. This overrides only the child process environment.
            env["TEXMF"] = "{" + ",".join(map(str, roots)) + "}"
            if not find_tex_file("pdflatex.ini", env):
                raise SystemExit("The installed TeX files do not include pdflatex.ini.")
            run(["pdftex", "-ini", "-etex", "-interaction=nonstopmode",
                 "-halt-on-error", "-jobname=pdflatex", "pdflatex.ini"], temp)

            maps = ["lm.map", "cm.map", "cmextra.map", "symbols.map",
                    "latxfont.map", "euler.map"]
            seen: set[str] = set()
            lines: list[str] = []
            for name in maps:
                path = find_tex_file(name, env)
                if not path:
                    if name in {"lm.map", "cm.map", "symbols.map"}:
                        raise SystemExit(f"Required installed font map is missing: {name}")
                    continue
                for line in Path(path).read_text(encoding="utf-8").splitlines():
                    if not line.strip() or line.lstrip().startswith("%"):
                        continue
                    key = line.split()[0]
                    if key not in seen:
                        seen.add(key)
                        lines.append(line)
            (temp / "pdftex.map").write_text("\n".join(lines) + "\n", encoding="utf-8")
            env["TEXFONTMAPS"] = str(temp) + os.pathsep
            command = ["pdftex", f"-fmt={temp / 'pdflatex.fmt'}", "-progname=pdflatex"]

        for _ in range(3):
            run(command + ["-interaction=nonstopmode", "-halt-on-error",
                           "-file-line-error", source.name], source.parent)

    source.with_suffix(".build.log").write_text("\n".join(logs), encoding="utf-8")
    pdf = source.with_suffix(".pdf")
    if not pdf.is_file() or pdf.stat().st_size == 0:
        raise SystemExit("TeX returned without a nonempty PDF.")
    print(f"Built {pdf.name} ({pdf.stat().st_size} bytes).")


if __name__ == "__main__":
    main()

