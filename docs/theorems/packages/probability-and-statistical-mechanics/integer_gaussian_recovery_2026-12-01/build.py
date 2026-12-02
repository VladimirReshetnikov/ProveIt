#!/usr/bin/env python3
"""Build the manuscript using an existing, functioning LaTeX installation."""

from pathlib import Path
import shutil
import subprocess


def main():
    root = Path(__file__).resolve().parent
    build = root / "build"
    build.mkdir(exist_ok=True)
    options = ["-interaction=nonstopmode", "-halt-on-error"]
    if shutil.which("latexmk"):
        subprocess.run(
            ["latexmk", "-pdf", "-pdflatex=pdflatex %O %S", *options,
             "-outdir=build", "paper.tex"],
            cwd=root, check=True,
        )
    elif shutil.which("pdflatex"):
        for _ in range(3):
            subprocess.run(
                ["pdflatex", *options, "-output-directory=build", "paper.tex"],
                cwd=root, check=True,
            )
    else:
        raise SystemExit("Install a functioning pdfLaTeX distribution to rebuild; paper.pdf is already included.")
    source = build / "paper.pdf"
    if not source.is_file() or source.stat().st_size == 0:
        raise SystemExit("LaTeX returned without creating a nonempty PDF.")
    shutil.copyfile(source, root / "paper.pdf")
    print(f"Created {root / 'paper.pdf'}")


if __name__ == "__main__":
    main()
