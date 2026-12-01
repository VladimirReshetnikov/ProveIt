#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py | tee verification.txt
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error main.tex > /dev/null
done
rm -f main.aux main.log main.out main.toc
