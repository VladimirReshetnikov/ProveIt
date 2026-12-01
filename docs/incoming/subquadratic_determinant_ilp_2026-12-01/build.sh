#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
mkdir -p build
paper=subquadratic_determinant_ilp
if command -v latexmk >/dev/null 2>&1; then
    latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build "$paper.tex"
elif command -v pdflatex >/dev/null 2>&1; then
    for pass in 1 2 3; do
        pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build "$paper.tex"
    done
elif command -v tectonic >/dev/null 2>&1; then
    tectonic --keep-logs --outdir build "$paper.tex"
else
    echo 'A complete LaTeX installation or Tectonic is required.' >&2
    exit 1
fi
cp "build/$paper.pdf" "$paper.pdf"
