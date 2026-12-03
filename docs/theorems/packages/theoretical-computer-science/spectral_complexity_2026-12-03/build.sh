#!/bin/sh
set -eu
cd "$(dirname "$0")"
OPENBLAS_NUM_THREADS=1 python3 verify.py > verification.txt
cat verification.txt
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
