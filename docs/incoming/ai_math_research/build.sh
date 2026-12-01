#!/usr/bin/env sh
set -eu
research_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$research_dir"
if command -v latexmk >/dev/null 2>&1; then
    latexmk -pdf -interaction=nonstopmode -halt-on-error determinant_bounds.tex lattice_recovery.tex
else
    for research_paper in determinant_bounds lattice_recovery; do
        for research_pass in 1 2 3; do
            pdflatex -interaction=nonstopmode -halt-on-error "$research_paper.tex"
        done
    done
fi
