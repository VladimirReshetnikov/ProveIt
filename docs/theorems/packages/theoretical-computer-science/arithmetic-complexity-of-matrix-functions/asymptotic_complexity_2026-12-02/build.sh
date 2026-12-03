#!/usr/bin/env bash
set -euo pipefail
research_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd "$research_root/papers"
for research_paper in expander_gaussian_hardness attention_loss_complexity; do
  if command -v tectonic >/dev/null 2>&1; then
    tectonic -X compile "${research_paper}.tex"
  elif command -v latexmk >/dev/null 2>&1; then
    latexmk -pdf -interaction=nonstopmode -halt-on-error "${research_paper}.tex"
  elif command -v pdflatex >/dev/null 2>&1; then
    pdflatex -interaction=nonstopmode -halt-on-error "${research_paper}.tex"
    pdflatex -interaction=nonstopmode -halt-on-error "${research_paper}.tex"
  else
    echo "Install Tectonic or a working pdflatex/latexmk distribution." >&2
    exit 1
  fi
done
