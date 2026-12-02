#!/bin/sh
set -eu
research_root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$research_root"
python3 reproducibility/verify.py > /dev/null
mkdir -p build
if command -v latexmk >/dev/null 2>&1; then
    latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
elif command -v pdflatex >/dev/null 2>&1; then
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex
elif command -v tectonic >/dev/null 2>&1; then
    tectonic --outdir build main.tex
else
    echo 'Install a working LaTeX distribution or Tectonic to rebuild the PDF.' >&2
    exit 1
fi
cp build/main.pdf main.pdf
echo 'Verified the exact identities and rebuilt main.pdf.'
