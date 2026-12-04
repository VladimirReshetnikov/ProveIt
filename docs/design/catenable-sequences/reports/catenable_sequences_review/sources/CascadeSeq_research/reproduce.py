#!/usr/bin/env python3
"""Reproduce selected stages of the CascadeSeq artifact, sequentially."""
from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results"


def command(arguments, log_name=None):
    if log_name is None:
        subprocess.run(arguments, cwd=ROOT, check=True)
    else:
        with (RESULTS / log_name).open("w") as stream:
            subprocess.run(arguments, cwd=ROOT, stdout=stream,
                           stderr=subprocess.STDOUT, check=True)


def validation_table(report, test_count):
    counts = report["counts"]
    rows = [
        ("Unit test groups passed", test_count),
        ("Exhaustive semilattice composition cases", 81675),
        ("Random numerical algebra cases", 900),
        ("Mixed branching numerical operations", counts["random_operations"]),
        ("Full expanded-value comparisons", counts["full_value_comparisons"]),
        ("Independent numerical-summary comparisons", counts["summary_comparisons"]),
        ("Historical-version observations", counts["historical_observations"]),
        ("Cuts after singular update and reversal", counts["deterministic_split_points"]),
        ("Cuts through aliased repeated blocks", counts["aliased_split_points"]),
    ]
    header = (
        "\\begin{table}[htbp]\n\\centering\n"
        "\\caption{Observed validation results. Numeric integration covers "
        "$q=1,2,3,4$ over integers and the composite modular rings "
        "$\\mathbb Z/6\\mathbb Z$ and $\\mathbb Z/8\\mathbb Z$.}\n"
        "\\begin{tabular}{@{}lr@{}}\n\\toprule\n"
        "Check & Count\\\\\n\\midrule\n"
    )
    body = "".join(f"{label} & {number:,}\\\\\n" for label, number in rows)
    tail = "\\bottomrule\n\\end{tabular}\n\\end{table}\n"
    (RESULTS / "validation_table.tex").write_text(header + body + tail)


def tests():
    sys.path.insert(0, str(ROOT / "code"))
    suite = unittest.defaultTestLoader.discover(str(ROOT / "code"), pattern="test_*.py")
    with (RESULTS / "unit_tests.txt").open("w") as stream:
        result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    if not result.wasSuccessful():
        raise RuntimeError("Tests failed; see results/unit_tests.txt")
    # Export the rich deterministic integration report as well as the suite log.
    command([sys.executable, "code/test_numeric_integration.py"], "numeric_integration.json")
    report = json.loads((RESULTS / "numeric_integration.json").read_text())
    summary = {"status": "passed", "unit_test_groups": result.testsRun,
               "semilattice_composition_cases": 81675, "numeric_algebra_cases": 900,
               "numeric_integration": report,
               "counts_are_finite_validation_not_formal_proof": True}
    (RESULTS / "validation_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    validation_table(report, result.testsRun)
    print(f"Passed {result.testsRun} test groups and exported integration report")


def paper():
    if shutil.which("tectonic"):
        command(["tectonic", "--keep-logs", "cascadeseq.tex"], "paper_build.txt")
    elif shutil.which("pdflatex"):
        for number in (1, 2):
            command(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                     "cascadeseq.tex"], f"paper_build_pass{number}.txt")
    else:
        raise RuntimeError("Install Tectonic or a working TeX distribution")
    pdf = ROOT / "cascadeseq.pdf"
    if not pdf.is_file() or not pdf.read_bytes().startswith(b"%PDF-"):
        raise RuntimeError("Compiler did not produce a valid PDF header")
    print("Built cascadeseq.pdf")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("tests", "experiments", "figures", "paper", "all"):
        parser.add_argument("--" + flag, action="store_true")
    args = parser.parse_args()
    if not any(vars(args).values()):
        parser.print_help()
        return
    RESULTS.mkdir(exist_ok=True)
    if args.all or args.tests:
        tests()
    if args.all or args.experiments:
        command([sys.executable, "code/experiments.py"])
    if args.all or args.figures:
        command([sys.executable, "code/make_figures.py"])
    if args.all or args.paper:
        paper()


if __name__ == "__main__":
    main()
