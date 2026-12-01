#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 code/verify_posterior_algebra.py --output verification/posterior_algebra.json
python3 code/verify_gamma.py
python3 code/make_figures.py
python3 companion/verify_correlated_baths.py
pdflatex -interaction=nonstopmode -halt-on-error disordered_tree_reconstruction.tex
pdflatex -interaction=nonstopmode -halt-on-error disordered_tree_reconstruction.tex
(
  cd companion
  pdflatex -interaction=nonstopmode -halt-on-error correlated_baths.tex
  pdflatex -interaction=nonstopmode -halt-on-error correlated_baths.tex
)
