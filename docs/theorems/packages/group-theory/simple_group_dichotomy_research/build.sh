#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 code/verify_constructions.py
if command -v kpsewhich >/dev/null 2>&1 && kpsewhich pdflatex.fmt >/dev/null 2>&1; then
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex
  bibtex paper
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex
elif command -v tectonic >/dev/null 2>&1; then
  tectonic --keep-logs --keep-intermediates paper.tex
else
  echo 'A complete TeX Live or configured Tectonic installation is required.' >&2
  exit 1
fi
