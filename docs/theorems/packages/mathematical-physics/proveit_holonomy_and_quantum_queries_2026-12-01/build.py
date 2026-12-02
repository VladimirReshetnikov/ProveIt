#!/usr/bin/env python3
"""Rebuild both papers; --checks additionally reruns the verification scripts.

Requires a TeX distribution with pdfTeX, latexmk, Latin Modern, and AMS fonts.
A missing TeX format/font-map cache is rebuilt locally without system changes.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run(args, *, env=None, log=None):
    if log is None:
        subprocess.run(args, cwd=ROOT, env=env, check=True)
        return
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open('w') as output:
        result = subprocess.run(args, cwd=ROOT, env=env, stdout=output,
                                stderr=subprocess.STDOUT)
    if result.returncode:
        print(log.read_text()[-7000:])
        raise SystemExit(f'Build failed; see {log}')


def kpse(name):
    result = subprocess.run(['kpsewhich', name], text=True, capture_output=True)
    return result.stdout.strip() if result.returncode == 0 else ''


def tex_environment():
    for program in ('pdflatex', 'pdftex', 'latexmk', 'kpsewhich'):
        if shutil.which(program) is None:
            raise SystemExit(f'Missing {program}; install a TeX distribution.')
    env = os.environ.copy()
    cache = ROOT / '.build' / 'texcache'
    cache.mkdir(parents=True, exist_ok=True)
    if not kpse('pdflatex.fmt'):
        if not (cache / 'pdflatex.fmt').exists():
            run(['pdftex', '-ini', '-etex', '-jobname=pdflatex',
                 '-progname=pdflatex', f'-output-directory={cache}',
                 'pdflatex.ini'], log=cache / 'format_build.txt')
        env['TEXFORMATS'] = str(cache) + os.pathsep + env.get('TEXFORMATS', '')
    if not kpse('pdftex.map'):
        maps = []
        for name in ('cm.map', 'cmextra.map', 'euler.map', 'latxfont.map',
                     'symbols.map', 'lm.map'):
            found = kpse(name)
            if not found:
                raise SystemExit(f'Missing font map {name}; install AMS and Latin Modern fonts.')
            maps.append(Path(found).read_text())
        (cache / 'pdftex.map').write_text('\n'.join(maps))
        env['TEXFONTMAPS'] = str(cache) + os.pathsep + env.get('TEXFONTMAPS', '')
    return env


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checks', action='store_true',
                        help='also rerun all exact and numerical diagnostics')
    args = parser.parse_args()
    if args.checks:
        run([sys.executable, 'code/verify_holonomy.py', '--output',
             'verification/holonomy_checks.json'])
        run([sys.executable, 'code/verify_quantum_queries.py'],
            log=ROOT / 'data' / 'quantum_verification.txt')
        run([sys.executable, 'code/verify_exceptional_characters.py'])
    run([sys.executable, 'code/make_figures.py'])
    env = tex_environment()
    for name in ('holonomy_kinetic_energy', 'quantum_permutation_queries'):
        run(['latexmk', '-g', '-pdf', '-interaction=nonstopmode',
             '-halt-on-error', name + '.tex'], env=env,
            log=ROOT / '.build' / (name + '_build.txt'))
        print(f'Built {name}.pdf')


if __name__ == '__main__':
    main()
