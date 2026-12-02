#!/usr/bin/env python3
"""Rebuild both research papers, with an offline minimal-TeX bootstrap.

Requires Python 3 and a TeX installation containing pdfTeX and the LaTeX
packages used by the papers. No downloads are performed. The supplied
figures are already present; plot_phase.py optionally regenerates them.
"""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / '.build'
BUILD.mkdir(exist_ok=True)
PROJECTS = ('tensor_transform_classification', 'counting_extensions')

def locate(name):
    result = subprocess.run(['kpsewhich', name], capture_output=True, text=True)
    return result.stdout.strip() if result.returncode == 0 else ''

def run(command, directory, env, logfile):
    with logfile.open('w') as log:
        result = subprocess.run(command, cwd=directory, env=env,
                                stdout=log, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f'Command failed; inspect {logfile}: {command[0]}')

def fingerprint(directory):
    return tuple(hashlib.sha256((directory / ('paper'+ext)).read_bytes()).hexdigest()
                 if (directory / ('paper'+ext)).exists() else ''
                 for ext in ('.aux', '.toc', '.out'))

for tool in ('pdflatex', 'pdftex', 'kpsewhich'):
    if not shutil.which(tool):
        raise SystemExit(f'Missing required TeX command: {tool}')

env = os.environ.copy()
format_arg = []
if not locate('pdflatex.fmt'):
    fmt = BUILD / 'pdflatex.fmt'
    if not fmt.exists():
        run(['pdftex', '-ini', '-etex', '-jobname=pdflatex',
             '-interaction=nonstopmode', 'pdflatex.ini'], BUILD, env,
            BUILD / 'format_build.log')
    if not fmt.exists():
        raise SystemExit('Could not create the missing pdflatex format.')
    format_arg = [f'-fmt={fmt}']

if not locate('pdftex.map'):
    names = ('lm.map', 'cm.map', 'cmextra.map', 'symbols.map', 'latxfont.map')
    maps = [Path(p) for name in names if (p := locate(name))]
    if not maps:
        raise SystemExit('No scalable-font maps are installed.')
    (BUILD / 'pdftex.map').write_text('\n'.join(p.read_text() for p in maps))
    env['TEXFONTMAPS'] = str(BUILD) + os.pathsep + env.get('TEXFONTMAPS', '')

report = {'papers': [], 'verification': [], 'network_downloads': False}
checks = (('tensor_transform_classification', 'verify.py'),
          ('counting_extensions', 'verify_extensions.py'))
for project, script in checks:
    run([sys.executable, script], ROOT / project, env,
        BUILD / (project + '_verification.log'))
    report['verification'].append({'project': project, 'status': 'passed'})

for project in PROJECTS:
    directory = ROOT / project
    prior = None
    for number in range(1, 5):
        run(['pdflatex', *format_arg, '-interaction=nonstopmode',
             '-halt-on-error', 'paper.tex'], directory, env,
            BUILD / f'{project}_pass{number}.log')
        current = fingerprint(directory)
        if current == prior:
            break
        prior = current
    else:
        raise RuntimeError(f'References did not stabilize for {project}.')
    log = (directory / 'paper.log').read_text(errors='replace')
    problems = [line for line in log.splitlines()
                if 'Overfull' in line or 'undefined' in line.lower()]
    if problems:
        raise RuntimeError(f'Unresolved layout/reference warnings in {project}: {problems}')
    report['papers'].append({'project': project, 'passes': number,
                            'pdf_bytes': (directory / 'paper.pdf').stat().st_size,
                            'unresolved_references': False,
                            'overfull_boxes': False})

(ROOT / 'build_report.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
