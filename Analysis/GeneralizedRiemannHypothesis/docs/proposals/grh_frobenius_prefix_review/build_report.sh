#!/bin/sh
set -eu
cd "$(dirname "$0")"
pdflatex -interaction=nonstopmode -halt-on-error grh_frobenius_prefix_review.tex
pdflatex -interaction=nonstopmode -halt-on-error grh_frobenius_prefix_review.tex
