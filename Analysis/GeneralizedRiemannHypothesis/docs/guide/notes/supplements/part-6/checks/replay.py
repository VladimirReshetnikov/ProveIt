#!/usr/bin/env python3
"""Replay the source guide's named checks; accepts the guide and Lean package roots."""
from pathlib import Path
import argparse
import subprocess
import sys

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('guide', type=Path)
    p.add_argument('grh', type=Path)
    p.add_argument('--justrh', type=Path,help='JustRH directory at c062bca17a28940ea2d203b3c629f784158457ed')
    a=p.parse_args()
    g,lean=a.guide.resolve(),a.grh.resolve()
    notes=g/'notes'
    hist=notes/'supplements'
    steps=[(notes/'check_sources.py',[str(lean)]),(notes/'check_examples.py',[]),(notes/'check_comparison.py',[])]
    if a.justrh:
        steps.append((notes/'check_reconstruction.py',[str(a.justrh.resolve())]))
    for part,names in [(1,['examples.py']),(2,['check_arithmetic.py','theta_checks.py','filtered_columns.py','local_corrections.py']),(3,['arithmetic_checks.py','geometry_checks.py','selmer_profiles.py']),(4,['run_examples.py'])]:
        steps.extend((hist/f'part-{part}'/'checks'/name,[]) for name in names)
    steps += [(hist/'part-3/checks/import_closure.py',[str(lean)]),(g/'addendum/part-5/checks/run_examples.py',[])]
    for script,args in steps:
        print(f'\n[{script.relative_to(g)}]',flush=True)
        subprocess.run([sys.executable,str(script),*args],cwd=script.parent,check=True)

if __name__=='__main__': main()
