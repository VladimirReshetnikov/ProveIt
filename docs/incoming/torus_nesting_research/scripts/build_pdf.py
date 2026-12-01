#!/usr/bin/env python3
"""Compile the supplied LaTeX, including a fallback for unindexed TeX formats."""
from pathlib import Path
import shutil
import subprocess

ROOT=Path(__file__).resolve().parents[1]
engine=shutil.which('pdflatex')
if not engine:
    raise SystemExit('Install a TeX distribution providing pdflatex first.')
args=[engine,'-interaction=nonstopmode','-halt-on-error','-jobname=torus_nesting']
kpse=shutil.which('kpsewhich')
def locate(name):
    if not kpse:
        return ''
    r=subprocess.run([kpse,name],capture_output=True,text=True)
    return r.stdout.strip()
if not locate('pdflatex.fmt'):
    fallback=Path('/var/lib/texmf/web2c/pdftex/pdflatex.fmt')
    if fallback.is_file():
        args.append('-fmt='+str(fallback))
maps=['lm.map','cm.map','cmextra.map','symbols.map']
prefix=''.join('\\pdfmapfile{+'+name+'}' for name in maps if locate(name))
args.append(prefix+'\\input{torus_nesting.tex}')
for run in range(3):
    result=subprocess.run(args,cwd=ROOT,capture_output=True,text=True)
    if result.returncode:
        print(result.stdout[-10000:])
        print(result.stderr)
        raise SystemExit(result.returncode)
log=(ROOT/'torus_nesting.log').read_text(errors='replace')
failures=[line for line in log.splitlines() if
          'Overfull' in line or 'undefined references' in line or
          ('Warning:' in line and 'undefined' in line)]
if failures:
    print('\n'.join(failures))
    raise SystemExit('Review the listed layout or reference issues.')
print('Compiled torus_nesting.pdf; no overfull boxes or unresolved references.')
