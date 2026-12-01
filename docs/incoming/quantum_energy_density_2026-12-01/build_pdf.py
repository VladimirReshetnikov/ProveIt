#!/usr/bin/env python3
"""Compile the manuscript with a normal or minimal installed TeX Live.

The fallback builds a temporary format and font map from installed sources;
it requires no network downloads and changes no global TeX configuration.
The fallback recipe also appears in the user's earlier ProveIt research
archive ai_math_research_extensions_2026-12-01.zip.
"""
from __future__ import annotations
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def run(command, cwd, env):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout[-14000:])
    return result.stdout


def environment(cache):
    env = os.environ.copy()
    located = subprocess.run(['kpsewhich', '-format=fmt', 'pdflatex.fmt'],
                             text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.DEVNULL)
    if located.returncode == 0 and located.stdout.strip():
        return env, 'configured TeX Live'
    trees = [Path('/usr/share/texlive/texmf-dist'), Path('/usr/share/texmf')]
    if not (trees[0] / 'tex/latex/base/latex.ltx').exists():
        raise RuntimeError('A TeX Live installation with LaTeX and Latin Modern is required')
    paths = {'TEXINPUTS': 'tex', 'TFMFONTS': 'fonts/tfm',
             'T1FONTS': 'fonts/type1', 'ENCFONTS': 'fonts/enc',
             'VFFONTS': 'fonts/vf', 'TEXFONTMAPS': 'fonts/map'}
    for key, subdir in paths.items():
        entries = [str(tree / subdir) + '//' for tree in trees
                   if (tree / subdir).exists()]
        env[key] = '.:' + ':'.join(entries) + ':'
    env['TEXFORMATS'] = str(cache) + ':'
    env['TEXFONTMAPS'] = str(cache) + ':' + env['TEXFONTMAPS']
    maps = [trees[1] / 'fonts/map/dvips/lm/lm.map']
    maps += [trees[0] / 'fonts/map/dvips/amsfonts' / name
             for name in ('cm.map', 'cmextra.map', 'latxfont.map', 'symbols.map')]
    (cache / 'pdftex.map').write_text('\n'.join(p.read_text() for p in maps if p.exists()))
    run(['pdftex', '-ini', '-etex', '-interaction=nonstopmode', '-halt-on-error',
         '-jobname=pdflatex', '-progname=pdflatex', r'\input pdflatex.ini'], cache, env)
    return env, 'temporary local format from installed TeX Live sources'


def main():
    if not shutil.which('pdflatex') or not shutil.which('kpsewhich'):
        raise RuntimeError('Install TeX Live including pdflatex, AMS, Latin Modern, and hyperref')
    paper = ROOT / 'quantum_energy_density.tex'
    with tempfile.TemporaryDirectory(prefix='quantum_energy_tex_') as temp:
        env, runtime = environment(Path(temp))
        for _ in range(3):
            output = run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error', paper.name],
                         ROOT, env)
    warnings = [line for line in output.splitlines()
                if any(s in line for s in ('Warning:', 'Overfull', 'Underfull'))]
    match = re.search(r'Output written on .*?\((\d+) pages?, (\d+) bytes\)', output, re.S)
    report = {'source': paper.name, 'pdf': paper.with_suffix('.pdf').name,
              'runtime': runtime, 'passes': 3,
              'pages': int(match.group(1)) if match else None,
              'bytes': paper.with_suffix('.pdf').stat().st_size,
              'warnings': warnings}
    (ROOT / 'results').mkdir(exist_ok=True)
    (ROOT / 'results/pdf_build_report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
