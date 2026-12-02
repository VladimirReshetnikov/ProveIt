#!/usr/bin/env bash
set -euo pipefail
package_root="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
cd "$package_root/clifford_currents"
python3 checks/verify.py
python3 make_figures.py
bash build.sh
cd "$package_root/disorder_allocation"
python3 checks/verify_allocation.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
