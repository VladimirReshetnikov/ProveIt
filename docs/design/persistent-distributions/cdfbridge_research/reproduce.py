"""Reproduce the CDFBridge validation, measurements, figures, and paper."""
from __future__ import annotations

import argparse
import importlib.metadata
import json
import platform
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def run(command, log, cwd=ROOT):
    print("Running:", " ".join(map(str, command)), flush=True)
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (ROOT / "experiments" / log).write_text(result.stdout)
    print(result.stdout[-4000:], end="", flush=True)
    if result.returncode:
        raise SystemExit(f"Failed ({result.returncode}); see experiments/{log}")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--skip-paper", action="store_true")
    parser.add_argument("--skip-benchmarks", action="store_true")
    parser.add_argument("--skip-figures", action="store_true")
    args = parser.parse_args()
    run([sys.executable, "tests/test_cdfbridge.py"], "validation.txt")
    report = json.loads((ROOT / "experiments" / "validation.json").read_text())
    if not report["passed"]:
        raise SystemExit("Validation report did not pass")
    if not args.skip_benchmarks:
        run([sys.executable, "experiments/operation_counts.py"], "operation_counts.txt")
    if not args.skip_figures:
        run([sys.executable, "scripts/make_figures.py"], "figures.txt")
    compiler = None
    if not args.skip_paper:
        if shutil.which("tectonic"):
            compiler = "tectonic"
            run([compiler, "--keep-logs", "cdfbridge.tex"], "paper_build.txt", ROOT / "paper")
        elif shutil.which("pdflatex"):
            compiler = "pdflatex"
            for i in range(2):
                run([compiler, "-interaction=nonstopmode", "-halt-on-error", "cdfbridge.tex"],
                    f"paper_build_pass{i+1}.txt", ROOT / "paper")
        else:
            raise SystemExit("Install Tectonic or pdfLaTeX, or use --skip-paper")
        if not (ROOT / "paper" / "cdfbridge.pdf").is_file():
            raise SystemExit("Compilation did not produce the PDF")
    environment = {"python": sys.version, "platform": platform.platform(),
                   "paper_compiler": compiler}
    try:
        environment["matplotlib"] = importlib.metadata.version("matplotlib")
    except importlib.metadata.PackageNotFoundError:
        environment["matplotlib"] = None
    (ROOT / "experiments" / "environment.json").write_text(json.dumps(environment, indent=2) + "\n")
    print("CDFBridge reproduction completed successfully.")

if __name__ == "__main__":
    main()
