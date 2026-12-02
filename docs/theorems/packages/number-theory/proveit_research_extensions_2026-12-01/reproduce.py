#!/usr/bin/env python3
"""Reproduce both research manuscripts, exact checks, and figures.

Run `python3 reproduce.py`, `--checks-only`, or `--pdfs-only`.
The environment's pdflatex is used. No network access is performed here.
"""
from __future__ import annotations

import argparse
import importlib.metadata
import json
import platform
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
PAPERS = (
    ("probability", "joint_density_moments"),
    ("arithmetic", "cubic_rank_fluctuations"),
)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--checks-only", action="store_true")
    modes.add_argument("--pdfs-only", action="store_true")
    args = parser.parse_args()
    report = {
        "scope": "Finite checks, illustrations, and PDF compilation; mathematical proofs are in the manuscripts.",
        "python": platform.python_version(),
        "packages": {},
        "steps": [],
    }
    for package in ("numpy", "scipy", "matplotlib", "mpmath", "sympy"):
        try:
            report["packages"][package] = importlib.metadata.version(package)
        except importlib.metadata.PackageNotFoundError:
            report["packages"][package] = "not installed"
    build = ROOT / "build"
    build.mkdir(exist_ok=True)

    def run(command: list[str], cwd: Path, log_name: str) -> None:
        print(f"Running {log_name}", flush=True)
        started = time.perf_counter()
        result = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
        output = result.stdout + result.stderr
        (build / f"{log_name}.log").write_text(output, encoding="utf-8")
        step = {"name": log_name, "command": [arg.replace(str(ROOT), ".") for arg in command],
                "cwd": str(cwd.relative_to(ROOT)) or ".",
                "returncode": result.returncode,
                "seconds": round(time.perf_counter() - started, 4)}
        if log_name.endswith("pass3"):
            step["latex_warnings"] = [line for line in output.splitlines()
                if "Warning" in line or "Overfull" in line or "Underfull" in line]
        report["steps"].append(step)
        if result.returncode:
            raise RuntimeError(f"{log_name} failed; see build/{log_name}.log\n{output[-3000:]}")

    try:
        if not args.pdfs_only:
            run([sys.executable, "code/reproduce.py"], ROOT / "probability", "probability_checks")
            run([sys.executable, "verify_cubic.py", "--max-n", "6"], ROOT / "arithmetic", "arithmetic_checks")
            run([sys.executable, "make_figure.py"], ROOT / "arithmetic", "arithmetic_figure")
        if not args.checks_only:
            if not shutil.which("pdflatex"):
                raise RuntimeError("pdflatex is required; install TeX Live or MiKTeX, or use --checks-only.")
            for folder, stem in PAPERS:
                output_dir = build / folder
                output_dir.mkdir(exist_ok=True)
                for pass_number in range(1, 4):
                    command = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                               f"-output-directory={output_dir}", f"{stem}.tex"]
                    run(command, ROOT / folder, f"{folder}_pdf_pass{pass_number}")
                shutil.copy2(output_dir / f"{stem}.pdf", ROOT / folder / f"{stem}.pdf")
        report["all_requested_steps_passed"] = True
    finally:
        (ROOT / "reproduction_report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("All requested reproduction steps passed.")


if __name__ == "__main__":
    main()

