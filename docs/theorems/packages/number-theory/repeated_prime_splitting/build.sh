#!/bin/sh
set -eu
cd "$(dirname "$0")"
python verify.py > verification.txt
pdflatex -interaction=nonstopmode -halt-on-error repeated_prime_splitting.tex
pdflatex -interaction=nonstopmode -halt-on-error repeated_prime_splitting.tex
