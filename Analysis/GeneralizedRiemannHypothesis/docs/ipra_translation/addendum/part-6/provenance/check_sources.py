#!/usr/bin/env python3
"""Check the source anchors against a local Git object database."""
import argparse
import json
from pathlib import Path
import subprocess

here=Path(__file__).resolve().parent
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout',type=Path)
    args=parser.parse_args()
    pins=json.loads((here/'sources.json').read_text())
    for row in pins['files']:
        spec=pins['revision']+':'+row['path']
        found=subprocess.check_output(['git','-C',str(args.checkout),'rev-parse',spec],text=True).strip()
        if found!=row['git_blob']:
            raise ValueError('Git object differs: '+row['path'])
    print(f"Verified {len(pins['files'])} source anchors at {pins['revision']}.")
