#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 verify.py
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null; done
