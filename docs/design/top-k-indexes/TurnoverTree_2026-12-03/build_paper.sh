#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if command -v tectonic >/dev/null 2>&1; then
  tectonic paper/paper.tex --keep-logs
else
  latexmk -pdf -interaction=nonstopmode -halt-on-error -cd paper/paper.tex
fi
