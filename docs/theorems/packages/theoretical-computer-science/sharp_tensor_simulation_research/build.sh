#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

# Existing data/ and figures/ are sufficient for a LaTeX-only build.
# Set REGENERATE=1 to repeat the arithmetic checks and regenerate them.
if [[ "${REGENERATE:-0}" == "1" ]]; then
  python3 code/verify_and_plot.py
fi

if command -v latexmk >/dev/null 2>&1; then
  latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
else
  pdflatex -interaction=nonstopmode -halt-on-error main.tex
  bibtex main
  pdflatex -interaction=nonstopmode -halt-on-error main.tex
  pdflatex -interaction=nonstopmode -halt-on-error main.tex
fi
