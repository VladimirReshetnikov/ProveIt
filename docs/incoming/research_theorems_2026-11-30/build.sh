#!/bin/sh
set -eu
research_root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$research_root"
python3 thermal_degrees/verify_thermal.py
python3 causal_lattice/verify_examples.py
for paper in thermal_degrees causal_lattice; do
    (
        cd "$paper"
        for pass in 1 2 3; do
            pdflatex -interaction=nonstopmode -halt-on-error "$paper.tex"
        done
    )
done
