#!/usr/bin/env python3
"""Reproduce the checks, build the manuscripts, and merge the research volume.

All subprocesses use argument lists rather than a shell. Run from anywhere;
paths are resolved relative to this file. The delivered PDFs can be read
without running this program. A standard TeX installation is required only
for --build, and pypdf is required only for merging the volume.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PAPERS = [
    ("Overview", Path("overview/research_overview.tex")),
    ("I. Exact cycle generation and finite-field descent", Path("arithmetic/chow_generation.tex")),
    ("II. Critical faces and finite-copy tensor extraction", Path("tensor/critical_faces.tex")),
    ("III. Uniform continuum comparison for matrix currents", Path("currents/matrix_current_continuum.tex")),
]


def run(args: list[str], directory: Path) -> None:
    print(f"[{directory.relative_to(ROOT)}] {' '.join(args)}", flush=True)
    subprocess.run(args, cwd=directory, check=True)


def verify(quick: bool) -> None:
    run([sys.executable, "verify_semigroups.py"], ROOT / "arithmetic")
    tensor = [sys.executable, "code/verify_critical_faces.py"]
    if quick:
        tensor.append("--quick")
    run(tensor, ROOT / "tensor")
    run([sys.executable, "verification/verify_currents.py"], ROOT / "currents")
    run([sys.executable, "verification/make_figure.py"], ROOT / "currents")


def build() -> None:
    latexmk = shutil.which("latexmk")
    pdflatex = shutil.which("pdflatex")
    if not latexmk and not pdflatex:
        raise SystemExit("Install a standard TeX distribution with latexmk or pdflatex.")
    for _, relative in PAPERS:
        paper = ROOT / relative
        if latexmk:
            run([latexmk, "-pdf", "-interaction=nonstopmode", "-halt-on-error", paper.name], paper.parent)
        else:
            for _ in range(3):
                run([pdflatex, "-interaction=nonstopmode", "-halt-on-error", paper.name], paper.parent)


def merge() -> None:
    try:
        from pypdf import PdfReader, PdfWriter
    except ImportError as exc:
        raise SystemExit("Install pypdf to merge PDFs: python3 -m pip install pypdf") from exc
    writer = PdfWriter()
    sections = []
    for title, relative in PAPERS:
        path = (ROOT / relative).with_suffix(".pdf")
        if not path.is_file():
            raise SystemExit(f"Missing {path}; build the component PDFs first.")
        first = len(writer.pages)
        reader = PdfReader(path)
        writer.append(reader, outline_item=title, import_outline=True)
        sections.append((title, first + 1, len(reader.pages)))
    writer.add_metadata({
        "/Title": "Three mathematical extensions of ProveIt",
        "/Author": "Research prepared with AI assistance",
        "/Subject": "Cycle generation, finite-copy tensor extraction, and matrix-current energetics",
        "/Keywords": "Chow rings, Tate classes, Hilbert bases, tensor extraction, Gaussian cones, matrix currents",
    })
    output = ROOT / "research_results.pdf"
    with output.open("wb") as stream:
        writer.write(stream)
    print(f"Merged {len(writer.pages)} pages into {output.name}")
    for title, start, count in sections:
        print(f"  page {start}: {title} ({count} pages)")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="Rerun the checks and figures.")
    parser.add_argument("--quick", action="store_true", help="Use the shorter tensor convergence grid.")
    parser.add_argument("--build", action="store_true", help="Build the TeX papers and merge the volume.")
    parser.add_argument("--merge-only", action="store_true", help="Merge existing PDFs without TeX.")
    args = parser.parse_args()
    if args.quick and not args.verify:
        parser.error("--quick requires --verify")
    if args.build and args.merge_only:
        parser.error("choose --build or --merge-only")
    if args.verify:
        verify(args.quick)
    if args.build or not (args.verify or args.merge_only):
        build()
        merge()
    elif args.merge_only:
        merge()


if __name__ == "__main__":
    main()
