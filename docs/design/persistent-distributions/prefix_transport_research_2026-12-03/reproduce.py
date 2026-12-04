#!/usr/bin/env python3
"""Run all exact checks and structural experiments; optionally rebuild figures.

Usage: python3 reproduce.py [--figures] [--pdf]
The default requires only Python 3.10+ and its standard library.
"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--figures", action="store_true", help="requires matplotlib and numpy")
    parser.add_argument("--pdf", action="store_true", help="requires a standard pdfLaTeX installation")
    args = parser.parse_args()
    commands = [
        [sys.executable, "code/test_prefix_transport.py"],
        [sys.executable, "code/example.py"],
        [sys.executable, "code/experiments.py"],
    ]
    if args.figures:
        commands.append([sys.executable, "code/make_figures.py"])
    if args.pdf:
        commands.extend([["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "paper.tex"]] * 2)
    (ROOT / "results").mkdir(exist_ok=True)
    with (ROOT / "results/reproduction.log").open("w") as log:
        for command in commands:
            log.write("COMMAND " + json.dumps(command) + "\n")
            log.flush()
            result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            log.write(result.stdout)
            log.write("EXIT " + str(result.returncode) + "\n")
            log.flush()
            print(result.stdout, end="")
            if result.returncode:
                raise SystemExit(result.returncode)
    print("All requested reproduction steps completed successfully.")


if __name__ == "__main__":
    main()
