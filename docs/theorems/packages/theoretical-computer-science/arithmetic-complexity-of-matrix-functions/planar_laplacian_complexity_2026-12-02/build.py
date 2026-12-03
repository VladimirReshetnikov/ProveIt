#!/usr/bin/env python3
"""Compile with Tectonic if available, otherwise with pdfLaTeX."""
from pathlib import Path
import shutil
import subprocess
import sys

root=Path(__file__).resolve().parent
source='planar_laplacian_complexity.tex'
logs=[]
commands = ([[shutil.which('tectonic'),source,'--keep-logs']]
            if shutil.which('tectonic') else
            [['pdflatex','-interaction=nonstopmode','-halt-on-error',source]]*3)
for command in commands:
    result=subprocess.run(command,cwd=root,text=True,capture_output=True)
    logs.append(result.stdout+result.stderr)
    if result.returncode:
        print(result.stdout+result.stderr)
        raise SystemExit(result.returncode)
(root/'verification').mkdir(exist_ok=True)
(root/'verification/latex_build.log').write_text('\n'.join(logs))
print('Compiled '+str(root/'planar_laplacian_complexity.pdf'))
