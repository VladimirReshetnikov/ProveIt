#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 verify.py | tee verification.txt
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
