#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
python3 verification/verify_reduction.py --output verification/verification.json
python3 verification/independent_check.py --output verification/independent_check.json
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
