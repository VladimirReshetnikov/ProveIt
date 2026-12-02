#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_certificate.py | tee verification.log
python3 fixed_lattice.py | tee lattice.log
python3 construct_cover.py --self-test | tee construction.log
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
