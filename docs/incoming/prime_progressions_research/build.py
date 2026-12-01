#!/usr/bin/env python3
"""Reproduce the finite certificates and compile paper.pdf with standard tools.

Requires Python >= 3.8 and pdflatex (except with --verify-only).
Uses only the Python standard library and never downloads dependencies.
The default verifies the recorded examples and runs three LaTeX passes.
"""

import argparse
from pathlib import Path
import shutil
import subprocess
import sys


def run(command, root, description):
    print("\n%s" % description, flush=True)
    subprocess.run(command, cwd=str(root), check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    stages = parser.add_mutually_exclusive_group()
    stages.add_argument("--verify-only", action="store_true",
                        help="Regenerate and verify the finite certificates without LaTeX")
    stages.add_argument("--pdf-only", action="store_true",
                        help="Compile the manuscript without regenerating certificates")
    parser.add_argument("--search", action="store_true",
                        help="Also regenerate the examples deterministically before verification")
    args = parser.parse_args()
    if args.pdf_only and args.search:
        parser.error("--search requires verification; omit --pdf-only")

    if sys.version_info < (3, 8):
        parser.exit(2, "Error: Python 3.8 or newer is required.\n")

    root = Path(__file__).resolve().parent
    latex = None
    if not args.verify_only:
        latex = shutil.which("pdflatex")
        if latex is None:
            parser.exit(
                2,
                "Error: pdflatex was not found on PATH. Install a standard LaTeX "
                "distribution with the packages listed in README.md, or use "
                "--verify-only to run the Python certificates.\n",
            )

    required = []
    if not args.pdf_only:
        required.append(root / "code" / "verify_examples.py")
    if not args.verify_only:
        required.append(root / "paper.tex")
    for path in required:
        if not path.is_file():
            parser.exit(2, "Error: required package file is missing: %s\n" % path)

    try:
        if not args.pdf_only:
            verify_command = [sys.executable, str(root / "code" / "verify_examples.py")]
            if args.search:
                verify_command.append("--search")
            run(verify_command, root, "Verifying exact finite certificates")
        if not args.verify_only:
            command = [latex, "-interaction=nonstopmode", "-halt-on-error",
                       "-file-line-error", "paper.tex"]
            for pass_number in range(1, 4):
                run(command, root, "Compiling paper.pdf: LaTeX pass %d of 3" % pass_number)
            pdf = root / "paper.pdf"
            if not pdf.is_file() or pdf.stat().st_size == 0:
                parser.exit(1, "Error: LaTeX finished without producing a nonempty paper.pdf.\n")
    except subprocess.CalledProcessError as error:
        tool = Path(error.cmd[0]).name
        message = "Error: %s exited with status %d." % (tool, error.returncode)
        if latex is not None and error.cmd[0] == latex:
            message += " See paper.log for the LaTeX diagnostic."
        parser.exit(1, message + "\n")
    except OSError as error:
        parser.exit(1, "Error: could not run the build command: %s\n" % error)

    print("\nBuild completed successfully.", flush=True)
    if not args.pdf_only:
        print("Certificates: data/verification_results.json and data/verification_summary.txt")
    if not args.verify_only:
        print("Manuscript: paper.pdf")
    return 0


if __name__ == "__main__":
    sys.exit(main())
