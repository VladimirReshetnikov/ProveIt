#!/usr/bin/env python3
"""Reproduce the exact finite checks and optionally compile the three PDFs."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run_checks() -> None:
    verification = ROOT / "verification"
    verification.mkdir(exist_ok=True)
    commands = [
        ("compressed_hankel", [sys.executable, str(ROOT / "code/verify_compressed_hankel.py"),
         "--output", str(verification / "compressed_hankel_verification.json")]),
        ("component_profiles", [sys.executable, str(ROOT / "code/verify_component_profiles.py"),
         "--output", str(verification / "component_profiles_verification.json")]),
    ]
    for name, command in commands:
        result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
        (verification / f"{name}_run.log").write_text(result.stdout + result.stderr)
        if result.returncode:
            raise RuntimeError(f"{name} checks failed; see verification/{name}_run.log")
        print(f"PASS: {name}")
    for name in ("compressed_hankel_verification.json", "component_profiles_verification.json"):
        report = json.loads((verification / name).read_text())
        if report["status"] != "PASS":
            raise RuntimeError(f"Non-PASS status in {name}")


def compile_pdfs() -> None:
    tectonic = shutil.which("tectonic")
    pdflatex = shutil.which("pdflatex")
    if not tectonic and not pdflatex:
        raise RuntimeError("Install Tectonic or a working pdflatex to rebuild the PDFs.")
    sources = [ROOT / "research_overview.tex",
               ROOT / "papers/sharp_matrix_query_realization.tex",
               ROOT / "papers/exact_component_profiles.tex"]
    for source in sources:
        command = ([tectonic, "--keep-logs", source.name] if tectonic else
                   [pdflatex, "-interaction=nonstopmode", "-halt-on-error", source.name])
        transcripts = []
        for _ in range(1 if tectonic else 2):
            result = subprocess.run(command, cwd=source.parent, text=True, capture_output=True)
            transcripts.append(result.stdout + result.stderr)
            if result.returncode:
                (ROOT / "verification" / f"{source.stem}_build.log").write_text("\n".join(transcripts))
                raise RuntimeError(f"PDF compilation failed for {source.name}; see its build log.")
        (ROOT / "verification" / f"{source.stem}_build.log").write_text("\n".join(transcripts))
        print(f"BUILT: {source.relative_to(ROOT).with_suffix('.pdf')}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="also compile every LaTeX source")
    options = parser.parse_args()
    run_checks()
    if options.pdf:
        compile_pdfs()
