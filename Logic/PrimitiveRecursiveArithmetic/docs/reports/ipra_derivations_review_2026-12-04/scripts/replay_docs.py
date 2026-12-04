#!/usr/bin/env python3
"""Rerun only the GRH report's 21 default checks in a disposable copy."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from _snapshot import PIN, require_snapshot

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('repository',type=Path)
ap.add_argument('output',type=Path)
a=ap.parse_args()
repository=require_snapshot(a.repository)
src=repository/'Logic/PrimitiveRecursiveArithmetic/docs/grh_ipra_translation'
a.output.mkdir(parents=True,exist_ok=True)
with tempfile.TemporaryDirectory(prefix='ipra-doc-replay-') as td:
    dst=Path(td)/'grh_ipra_translation'
    shutil.copytree(src,dst)
    start=time.monotonic()
    r=subprocess.run([sys.executable,'-B','verify.py'],cwd=dst,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    elapsed=time.monotonic()-start
    (a.output/'grh_doc_replay.log').write_text(r.stdout)
    receipt={'command':'python3 -B verify.py','scope':'21 default Python/native checks only; no --lean or --artifacts',
             'source_commit':PIN,'exit_code':r.returncode,'elapsed_seconds':elapsed}
    (a.output/'grh_doc_replay_result.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))
    raise SystemExit(r.returncode)
