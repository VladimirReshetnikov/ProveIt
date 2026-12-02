#!/usr/bin/env python3
"""Rebuild both papers and rerun the reference checks.

Requires Python 3.10+ and a working pdflatex installation with the packages
listed by the papers. The prebuilt figure is included; --plots regenerates
it using numpy and matplotlib. No network access is needed.
"""
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
PAPERS = (
    ('lowrank_gaussian', 'lowrank_gaussian_complexity'),
    ('witness_index', 'thin_product_witness_index'),
)


def run(args, cwd=None, **kwargs):
    subprocess.run([str(x) for x in args], cwd=cwd, check=True, **kwargs)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--plots', action='store_true', help='Regenerate figures')
    parser.add_argument('--skip-pdf', action='store_true', help='Only run checks')
    args = parser.parse_args()
    run([sys.executable, ROOT/'lowrank_gaussian/code/verify_identities.py',
         '--output', ROOT/'lowrank_gaussian/verification.json'])
    run([sys.executable, ROOT/'witness_index/code/test_reference_index.py'])
    if args.plots:
        run([sys.executable, ROOT/'lowrank_gaussian/code/plot_exponents.py'])
    if args.skip_pdf:
        return
    engine = shutil.which('pdflatex')
    if not engine:
        raise SystemExit('pdflatex is required to rebuild the supplied PDFs.')
    # Optional environment overrides support unusual minimal TeX runtimes.
    # They are unnecessary on a normal TeX Live or MiKTeX installation.
    format_file = os.environ.get('RESEARCH_PDFLATEX_FORMAT')
    for directory, job in PAPERS:
        cwd = ROOT/directory
        with tempfile.TemporaryDirectory(prefix='complexity-paper-') as temp:
            command = [engine]
            if format_file:
                command.append('-fmt='+str(Path(format_file).resolve()))
            command += ['-interaction=nonstopmode', '-halt-on-error',
                        '-file-line-error', '-output-directory='+temp,
                        '-jobname='+job, 'paper.tex']
            for _ in range(3):
                result = subprocess.run(command, cwd=cwd, text=True,
                                        stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT)
                if result.returncode:
                    print(result.stdout)
                    raise SystemExit('LaTeX compilation failed for '+directory)
            log = (Path(temp)/(job+'.log')).read_text(errors='replace')
            warnings = [line for line in log.splitlines()
                        if 'Overfull' in line or 'undefined' in line.lower()]
            if warnings:
                print('\n'.join(warnings))
            shutil.copy2(Path(temp)/(job+'.pdf'), cwd/(job+'.pdf'))
            print('Built', directory+'/'+job+'.pdf')


if __name__ == '__main__':
    main()
