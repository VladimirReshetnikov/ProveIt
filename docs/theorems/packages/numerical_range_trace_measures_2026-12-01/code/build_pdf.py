#!/usr/bin/env python3
"""Compile the paper with a local TeX Live installation, without downloading.

Run from any directory: python3 code/build_pdf.py

The mathematical checks use Python packages listed in requirements.txt.
This build script itself uses only the Python standard library. A working
TeX installation with the packages imported by paper.tex is required.
If the installation has the package sources but lacks a prebuilt pdflatex
format or font map, temporary local copies are generated. System files
and user TeX settings are never modified.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def run(command, *, env=None):
    result = subprocess.run(command, cwd=ROOT, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(
            f"Command failed ({result.returncode}): {command[0]}\n"
            + result.stdout[-14000:])
    return result.stdout


def tex_path(name):
    result = subprocess.run(["kpsewhich", name], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    value = result.stdout.strip()
    return Path(value) if result.returncode == 0 and value else None


def main():
    for command in ("pdflatex", "pdftex", "kpsewhich"):
        if not shutil.which(command):
            raise RuntimeError(f"A TeX installation providing {command} is required.")

    env = os.environ.copy()
    with tempfile.TemporaryDirectory(prefix="numerical-range-paper-") as temp:
        work = Path(temp)
        command = ["pdflatex"]
        local_format = not bool(tex_path("pdflatex.fmt"))
        local_map = not bool(tex_path("pdftex.map"))

        if local_format:
            ini = tex_path("pdflatex.ini")
            if ini is None:
                raise RuntimeError("pdflatex.ini was not found in the TeX installation.")
            run(["pdftex", "-ini", "-etex", "-interaction=nonstopmode",
                 "-halt-on-error", "-jobname=pdflatex",
                 f"-output-directory={work}", str(ini)], env=env)
            command.append(f"-fmt={work / 'pdflatex'}")

        if local_map:
            names = ("lm.map", "cm.map", "cmextra.map", "symbols.map",
                     "latxfont.map", "euler.map")
            paths = [tex_path(name) for name in names]
            missing = [name for name, path in zip(names, paths) if path is None]
            if missing:
                raise RuntimeError("Missing TeX font maps: " + ", ".join(missing))
            (work / "pdftex.map").write_bytes(
                b"\n".join(path.read_bytes() for path in paths if path is not None))
            # The final empty component retains TeX's normal search defaults.
            env["TEXFONTMAPS"] = str(work) + os.pathsep + env.get("TEXFONTMAPS", "")

        command += ["-interaction=nonstopmode", "-halt-on-error",
                    "-file-line-error", f"-output-directory={work}", "paper.tex"]
        for pass_number in range(1, 4):
            run(command, env=env)
            print(f"LaTeX pass {pass_number}/3 completed.")

        final_log = (work / "paper.log").read_text(errors="replace")
        warnings = [line for line in final_log.splitlines()
                    if "Warning:" in line or "Overfull" in line or "Underfull" in line]
        pdf = work / "paper.pdf"
        if not pdf.is_file() or pdf.stat().st_size == 0:
            raise RuntimeError("LaTeX did not produce a nonempty PDF.")
        shutil.copyfile(pdf, ROOT / "paper.pdf")

        report = {
            "engine": run(["pdflatex", "--version"]).splitlines()[0],
            "passes": 3,
            "temporary_format_required": local_format,
            "temporary_font_map_required": local_map,
            "network_access_required": False,
            "final_log_warnings": warnings,
            "pdf_size_bytes": (ROOT / "paper.pdf").stat().st_size,
            "result": "successful"
        }
        (ROOT / "verification").mkdir(exist_ok=True)
        (ROOT / "verification" / "latex_build.json").write_text(
            json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"Built {ROOT / 'paper.pdf'}")
        if warnings:
            print("Final log diagnostics:\n" + "\n".join(warnings))


if __name__ == "__main__":
    main()
