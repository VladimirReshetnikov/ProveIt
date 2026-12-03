#!/usr/bin/env python3
"""Reproduce exact checks and compile the research PDFs.

The verification scripts use only the Python standard library.  PDF compilation
uses Tectonic (with its local TeX bundle) or a complete pdfLaTeX installation.
"""
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(args, cwd):
    print('Running:', ' '.join(map(str, args)), flush=True)
    subprocess.run(args, cwd=cwd, check=True)


def main():
    for name in ('verify_tensor_order.py', 'verify_finite_memory.py'):
        run([sys.executable, ROOT / 'code' / name], ROOT)
    tectonic = shutil.which('tectonic')
    pdflatex = shutil.which('pdflatex')
    if tectonic is None and pdflatex is None:
        raise SystemExit('Install Tectonic or TeX Live to rebuild the PDFs.')
    tex_files = [ROOT / 'research_overview.tex'] + sorted((ROOT / 'papers').glob('*.tex'))
    for tex in tex_files:
        if tectonic:
            run([tectonic, '--keep-logs', tex.name], tex.parent)
        else:
            for _ in range(2):
                run([pdflatex, '-interaction=nonstopmode', '-halt-on-error', tex.name], tex.parent)
    print('All checks and PDF builds completed successfully.')


if __name__ == '__main__':
    main()
