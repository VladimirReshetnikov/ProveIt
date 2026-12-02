#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 code/verify_exact.py --json data/verification_results.json
python3 code/plot_laws.py
latexmk -pdf -interaction=nonstopmode -halt-on-error rank_fluctuations.tex
