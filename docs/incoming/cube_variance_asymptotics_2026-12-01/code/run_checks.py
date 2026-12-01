"""Run every delivered exact finite check and write an execution receipt."""
from pathlib import Path
import subprocess
import sys
import json
import time

ROOT=Path(__file__).resolve().parents[1]
commands=[
    [sys.executable,str(ROOT/'code'/'algebra_certificate.py')],
    [sys.executable,str(ROOT/'code'/'verify_barycentric.py'),'--output',
     str(ROOT/'verification'/'barycentric_results.json')],
    [sys.executable,str(ROOT/'code'/'verify_symmetric_lift.py'),'--output',
     str(ROOT/'verification'/'symmetric_results.json')],
]
receipts=[]
for command in commands:
    started=time.monotonic()
    result=subprocess.run(command,cwd=ROOT,text=True,capture_output=True)
    print(result.stdout,end='')
    if result.stderr:
        print(result.stderr,file=sys.stderr,end='')
    receipts.append({'script':Path(command[1]).name,'exit_code':result.returncode,
                     'elapsed_seconds':round(time.monotonic()-started,3)})
    if result.returncode:
        raise SystemExit(result.returncode)
receipt={'status':'all exact finite checks passed','python':sys.version.split()[0],
         'runs':receipts,
         'scope':'Finite exact verification supports the written proof; no proof-assistant formalization.'}
(ROOT/'verification'/'run_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('ALL EXACT FINITE CHECKS PASSED')
