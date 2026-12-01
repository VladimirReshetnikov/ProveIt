#!/usr/bin/env python3
"""Rebuild both papers with a standard pdflatex installation."""

from pathlib import Path
import subprocess


def main():
    root = Path(__file__).resolve().parent
    papers = [
        root / "optics" / "local_optical_probability.tex",
        root / "orthogonality" / "rational_orthogonal_rank.tex",
    ]
    for source in papers:
        for _ in range(3):
            subprocess.run(
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", source.name],
                cwd=source.parent,
                check=True,
            )
        print(f"Built {source.with_suffix('.pdf').relative_to(root)}")


if __name__ == "__main__":
    main()
