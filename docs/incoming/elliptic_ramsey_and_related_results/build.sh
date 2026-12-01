#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
for article in elliptic/elliptic_ramsey primes/prime_signatures circulant/circulant
do
    directory=$(dirname -- "$article")
    basename=$(basename -- "$article")
    (
        cd -- "$directory"
        pdflatex -interaction=nonstopmode -halt-on-error "$basename.tex"
        pdflatex -interaction=nonstopmode -halt-on-error "$basename.tex"
    )
done
pdflatex -interaction=nonstopmode -halt-on-error research_report.tex
pdflatex -interaction=nonstopmode -halt-on-error research_report.tex
