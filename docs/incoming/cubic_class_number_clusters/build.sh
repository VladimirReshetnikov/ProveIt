#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python verify.py > verification.json
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
