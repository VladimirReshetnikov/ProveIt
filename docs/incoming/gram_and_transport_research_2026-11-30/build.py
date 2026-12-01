#!/usr/bin/env python3
"""Compile the supplied papers with a working standard pdflatex installation."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
DOCS = [ROOT / 'gram_factorization' / 'gram_factorization.tex',
        ROOT / 'sharp_transport' / 'sharp_transport.tex']

for source in DOCS:
    for pass_number in (1, 2, 3):
        result = subprocess.run(
            ['pdflatex', '-interaction=nonstopmode', '-halt-on-error', source.name],
            cwd=source.parent, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT)
        if result.returncode:
            print(result.stdout, file=sys.stderr)
            raise SystemExit(f'LaTeX failed for {source.name}, pass {pass_number}.')
    print(source.with_suffix('.pdf'))
