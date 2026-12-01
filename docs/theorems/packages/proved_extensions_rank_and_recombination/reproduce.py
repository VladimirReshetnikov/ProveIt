#!/usr/bin/env python3
"""Reproduce the verification, figures, and PDFs in this research archive."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent


def run(command: list[str], cwd: Path = ROOT) -> str:
    result = subprocess.run(command, cwd=cwd, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        raise SystemExit(result.returncode)
    return result.stdout


def verify() -> None:
    output = run([sys.executable, str(ROOT / "rank_spectrum/code/verify_spectrum.py")])
    exhaustive = json.loads(output)
    print("Rank exhaustive check:", exhaustive["status"],
          exhaustive["total_full_quadratic_perturbations"], "perturbations")

    output = run([sys.executable, str(ROOT / "rank_spectrum/code/audit_walsh.py")])
    audit = json.loads(output)
    destination = ROOT / "rank_spectrum/code/audit_walsh_results.json"
    destination.write_text(json.dumps(audit, indent=2) + "\n")
    print("Independent Walsh audit:", audit["status"], audit["trials"], "cases")

    output = run([sys.executable, str(ROOT / "biased_recombination/code/verify.py")])
    quantum = json.loads(output)
    assert all(quantum[k]["status"] == "PASS"
               for k in ("exact", "floating", "crossover_derivative"))
    print("Quantum checks: PASS;", quantum["exact"]["exact_assertions"],
          "exact assertions plus numerical and symbolic checks")


def figures() -> None:
    output = run([sys.executable, str(ROOT / "biased_recombination/code/make_figures.py")])
    json.loads(output)
    print("Rebuilt three PDF/PNG figures and their CSV data.")


def pdfs(format_path: str | None, explicit_maps: bool) -> None:
    executable = shutil.which("pdflatex")
    if executable is None:
        raise SystemExit("pdfLaTeX was not found. Install TeX Live or read the supplied PDFs.")
    for folder, stem in (("rank_spectrum", "rank_spectrum"),
                         ("biased_recombination", "paper")):
        directory = ROOT / folder
        build = directory / "build"
        build.mkdir(exist_ok=True)
        command = [executable, "-interaction=nonstopmode", "-halt-on-error",
                   "-file-line-error", "-output-directory=build"]
        if format_path:
            command.append("-fmt=" + str(Path(format_path).resolve()))
        if explicit_maps:
            command.append(r"\pdfmapfile{+lm.map}\pdfmapfile{+cm.map}"
                           r"\pdfmapfile{+symbols.map}\input{" + stem + ".tex}")
        else:
            command.append(stem + ".tex")
        for pass_number in range(1, 4):
            output = run(command, directory)
            (build / f"pass{pass_number}.txt").write_text(output)
        shutil.copy2(build / (stem + ".pdf"), directory / (stem + ".pdf"))
        print("Rebuilt", folder + "/" + stem + ".pdf")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="run all computational checks")
    parser.add_argument("--figures", action="store_true", help="regenerate figures and CSV data")
    parser.add_argument("--pdf", action="store_true", help="compile both manuscripts")
    parser.add_argument("--pdflatex-format", help="optional existing pdfLaTeX format file")
    parser.add_argument("--explicit-font-maps", action="store_true",
                        help="explicitly load Latin Modern, Computer Modern, and AMS maps")
    args = parser.parse_args()
    all_steps = not (args.verify or args.figures or args.pdf)
    if args.verify or all_steps:
        verify()
    if args.figures or all_steps:
        figures()
    if args.pdf or all_steps:
        pdfs(args.pdflatex_format, args.explicit_font_maps)


if __name__ == "__main__":
    main()
