#!/usr/bin/env python3
"""Compile the paper offline with an installed TeX Live distribution.

Normally uses the installed pdflatex format and maps. If Debian TeX files
exist but the generated search database/format/maps are absent, create
private build support from those installed files. No network is used.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess

ROOT=Path(__file__).resolve().parents[1]
CACHE=ROOT/'build_cache'
RESULTS=ROOT/'results'
RESULTS.mkdir(exist_ok=True)
env=os.environ.copy()
logs=[]

def command(args,cwd=ROOT):
    p=subprocess.run(args,cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    logs.append('$ '+' '.join(args)+'\n'+p.stdout)
    (RESULTS/'build_log.txt').write_text('\n\n'.join(logs))
    if p.returncode:
        raise RuntimeError('LaTeX command failed; see results/build_log.txt\n'+p.stdout[-3000:])
    return p.stdout

def locate(name):
    p=subprocess.run(['kpsewhich',name],env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
    return p.stdout.strip()

if not shutil.which('pdflatex'):
    raise SystemExit('Install TeX Live with pdflatex, Latin Modern, AMS, geometry, microtype, and hyperref.')

fmt=locate('pdflatex.fmt')
if not fmt or not locate('latex.ltx'):
    trees=[Path('/usr/share/texlive/texmf-dist'),Path('/usr/share/texmf')]
    trees=[p for p in trees if p.is_dir()]
    if trees:
        env['TEXMF']='{'+','.join(str(p) for p in trees)+'}'
    CACHE.mkdir(exist_ok=True)
    fmt=str(CACHE/'pdflatex.fmt')
    if not Path(fmt).exists():
        ini=locate('pdflatex.ini')
        if not ini:
            raise SystemExit('No installed pdflatex.ini was found.')
        command(['pdftex','-ini','-etex','-interaction=nonstopmode','-halt-on-error',
                 '-jobname=pdflatex','-progname=pdflatex',ini],cwd=CACHE)

if not locate('pdftex.map'):
    CACHE.mkdir(exist_ok=True)
    maps=[]
    for name in ['cm.map','cmextra.map','symbols.map','euler.map','latxfont.map','lm.map']:
        path=locate(name)
        if path:
            maps.append(Path(path).read_text())
    if not maps:
        raise SystemExit('No installed font maps found.')
    (CACHE/'pdftex.map').write_text('\n'.join(maps))
    env['TEXFONTMAPS']=str(CACHE)+':'+env.get('TEXFONTMAPS','')+':'

for _ in range(3):
    command(['pdflatex','-fmt='+fmt,'-interaction=nonstopmode','-halt-on-error','sharp_reverse_entropy.tex'])

log=(ROOT/'sharp_reverse_entropy.log').read_text(errors='replace')
warnings=[line for line in log.splitlines() if any(x in line for x in ['Overfull','Underfull','Warning:','undefined'])]
summary={'status':'passed','engine':command(['pdflatex','--version']).splitlines()[0],
         'passes':3,'warnings':warnings,'pdf_size_bytes':(ROOT/'sharp_reverse_entropy.pdf').stat().st_size,
         'network_used':False}
(RESULTS/'build_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
