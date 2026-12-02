#!/usr/bin/env python3
"""Compile paper.tex with pdfLaTeX; no network or package installation.

On a normal TeX Live/MiKTeX installation this simply runs pdfLaTeX three times.
For the supplied runtime, installed TeX files exist but generated format and
filename databases may not. A local format is then built under .build/tex.
"""
from pathlib import Path
import os
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / ".build" / "tex"
WORK.mkdir(parents=True, exist_ok=True)
env = os.environ.copy()
engine = shutil.which("pdflatex")
if not engine:
    raise SystemExit("pdfLaTeX is required; install a LaTeX distribution.")

def run(command, cwd, logpath):
    result = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    logpath.write_text(result.stdout)
    if result.returncode:
        print(result.stdout[-10000:])
        raise SystemExit(f"Compilation failed; see {logpath}")
    return result.stdout

lookup = subprocess.run(["kpsewhich","pdflatex.fmt"],
                        stdout=subprocess.PIPE,text=True,env=env) if shutil.which("kpsewhich") else None
prefix = ""
if lookup is None or not lookup.stdout.strip():
    trees = [Path("/usr/share/texmf"), Path("/usr/share/texlive/texmf-dist")]
    if not all(t.is_dir() for t in trees):
        raise SystemExit("The pdfLaTeX format is missing. Configure the local TeX distribution.")
    # These are legitimate TeX configuration variables, not reused HOME variables.
    env["TEXMF"] = "{" + ",".join(str(t) for t in trees) + "}"
    env["TEXFORMATS"] = str(WORK) + ":"
    ini = trees[1]/"tex/latex/tex-ini-files/pdflatex.ini"
    if not (WORK/"pdflatex.fmt").is_file():
        run([shutil.which("pdftex") or "pdftex","-ini","-etex",
             "-jobname=pdflatex","-progname=pdflatex","-interaction=nonstopmode",
             "-halt-on-error",str(ini)], WORK, WORK/"format-build.txt")
    # Avoid reliance on a generated system-wide pdftex.map.
    maps = ["lm.map","cm.map","cmextra.map","latxfont.map","symbols.map"]
    prefix = "".join("\\pdfmapfile{+"+name+"}" for name in maps)

texinput = prefix + "\\input{paper.tex}" if prefix else "paper.tex"
for iteration in range(1,4):
    run([engine,"-interaction=nonstopmode","-halt-on-error","-jobname=paper",texinput],
        ROOT, WORK/f"pass-{iteration}.txt")
log = (ROOT/"paper.log").read_text(errors="replace")
bad = [s for s in ["There were undefined references","undefined on input line",
                  "Overfull \\hbox","Overfull \\vbox","LaTeX Error"] if s in log]
if bad:
    raise SystemExit("Review final LaTeX log: "+", ".join(bad))
print("Compiled paper.pdf with resolved references and no overfull boxes.")
