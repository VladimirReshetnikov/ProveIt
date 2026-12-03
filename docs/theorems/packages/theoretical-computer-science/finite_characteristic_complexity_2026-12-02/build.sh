#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 checks.py | tee checks.txt
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
