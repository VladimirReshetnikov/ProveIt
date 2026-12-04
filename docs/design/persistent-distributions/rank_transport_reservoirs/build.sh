#!/usr/bin/env bash
set -euo pipefail
package_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
cd -- "$package_dir"
python3 code/test_rank_transport.py
python3 code/experiments.py
python3 code/make_figures.py
cd paper
if command -v tectonic >/dev/null 2>&1; then
    tectonic paper.tex
elif command -v latexmk >/dev/null 2>&1; then
    latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
else
    printf '%s\n' 'Install Tectonic or a complete LaTeX distribution with latexmk.' >&2
    exit 1
fi
