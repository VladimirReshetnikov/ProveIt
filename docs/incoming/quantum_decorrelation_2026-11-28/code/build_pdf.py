#!/usr/bin/env python3
"""Build the manuscript, including a local fallback for unpackaged TeX Live.

Normal TeX installations use latexmk directly. Some execution containers have
TeX source trees but no generated format or font-map files; the fallback builds
these in a temporary directory without changing the system installation.
"""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]


def lookup(name, env):
    r=subprocess.run(['kpsewhich','-engine=pdftex','-progname=pdflatex',name],
                     env=env,text=True,capture_output=True)
    return r.stdout.strip()


def run(env):
    command=['latexmk','-g','-pdf','-interaction=nonstopmode','-halt-on-error','paper.tex']
    r=subprocess.run(command,cwd=ROOT,env=env,text=True,capture_output=True)
    (ROOT/'results'/'pdf_build.log').write_text(r.stdout+r.stderr,encoding='utf-8')
    if r.returncode:
        print((r.stdout+r.stderr)[-6000:])
        raise SystemExit(r.returncode)
    print('Built paper.pdf; build transcript saved in results/pdf_build.log.')


def main():
    env=os.environ.copy()
    if not shutil.which('latexmk') or not shutil.which('pdflatex'):
        raise SystemExit('Install a standard TeX Live or MiKTeX distribution with latexmk and BibTeX.')
    if lookup('pdflatex.fmt',env) and lookup('pdftex.map',env) and lookup('latex.ltx',env):
        run(env)
        return
    roots=[Path('/usr/share/texlive/texmf-dist'),Path('/usr/share/texmf')]
    if not all(p.is_dir() for p in roots):
        raise SystemExit('TeX formats are missing. Finish configuring your TeX distribution and retry.')
    env['TEXMF']='{'+','.join(map(str,roots))+'}'
    with tempfile.TemporaryDirectory(prefix='quantum-decorrelation-tex-') as tmp:
        p=Path(tmp)
        (p/'language.dat').write_text('english hyphen.tex\n')
        env['TEXINPUTS']=str(p)+':.:'
        command=['pdftex','-ini','-etex','-interaction=nonstopmode',
                 '-halt-on-error','-jobname=pdflatex','pdflatex.ini']
        r=subprocess.run(command,cwd=p,env=env,text=True,capture_output=True)
        if r.returncode:
            print((r.stdout+r.stderr)[-6000:])
            raise SystemExit(r.returncode)
        entries={}
        for name in ['lm.map','cm.map','cmextra.map','symbols.map','euler.map','latxfont.map']:
            found=lookup(name,env)
            if found:
                for line in Path(found).read_text().splitlines():
                    if line.strip() and not line.lstrip().startswith('%'):
                        entries.setdefault(line.split()[0],line)
        (p/'pdftex.map').write_text('\n'.join(entries.values())+'\n')
        env['TEXFORMATS']=str(p)+':'
        env['TEXFONTMAPS']=str(p)+':'
        env['TEXINPUTS']='.:'+':'.join(str(x/'tex')+'//' for x in roots)+':'
        run(env)


if __name__=='__main__':
    main()
