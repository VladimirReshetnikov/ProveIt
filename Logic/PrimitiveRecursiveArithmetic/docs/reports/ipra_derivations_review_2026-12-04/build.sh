#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if command -v tectonic >/dev/null 2>&1; then
  tectonic --keep-logs report.tex
elif command -v latexmk >/dev/null 2>&1; then
  latexmk -xelatex -interaction=nonstopmode -halt-on-error report.tex
else
  printf '%s\n' 'Install Tectonic or XeLaTeX with latexmk, and the DejaVu fonts.' >&2
  exit 1
fi
