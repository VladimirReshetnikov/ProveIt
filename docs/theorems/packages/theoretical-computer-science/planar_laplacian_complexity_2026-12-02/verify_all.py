#!/usr/bin/env python3
"""Re-run the independent finite verification suites."""
from pathlib import Path
import json
import subprocess
import sys
import time

root=Path(__file__).resolve().parent
(root/'verification').mkdir(exist_ok=True)
records=[]
for name in ['verify_planar_response.py','verify_planar_fixed_mass.py','reference_checks.py']:
    start=time.perf_counter()
    result=subprocess.run([sys.executable,str(root/'code'/name)],cwd=root,text=True,capture_output=True)
    (root/'verification'/(Path(name).stem+'.log')).write_text(result.stdout+result.stderr)
    records.append({'script':name,'exit_code':result.returncode,'seconds':round(time.perf_counter()-start,3)})
    print(name, 'PASS' if result.returncode==0 else 'FAIL',flush=True)
    if result.returncode:
        print(result.stdout+result.stderr)
        raise SystemExit(result.returncode)
(root/'verification/verification_summary.json').write_text(json.dumps({'status':'passed','suites':records},indent=2)+'\n')
print('All finite verification suites passed. See the paper for the proofs.')
