#!/usr/bin/env python3
"""Run the complete, finite reproduction suite and save exact receipts."""
from pathlib import Path
import csv
import json
import platform
import re
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
OUT=HERE/"results"
OUT.mkdir(exist_ok=True)
jobs=[
    ("unit_tests", [sys.executable,"-m","unittest","discover","-s","tests","-v"]),
    ("virtual_locality", [sys.executable,"tests/verify_virtual_locality.py",
                         "--max-n","6","--output","results/virtual_locality.json"]),
    ("centroid_independent", [sys.executable,"tests/verify_centroid_monoid.py",
                             "--output","results/centroid_monoid.json"]),
    ("memory_history", [sys.executable,"tests/record_memory_results.py"]),
    ("subdivision_counts", [sys.executable,"experiments.py"]),
]
receipts=[]; logs=[]
for name,cmd in jobs:
    start=time.perf_counter()
    r=subprocess.run(cmd,cwd=HERE,text=True,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT)
    receipt={"name":name,"command":["python3",*cmd[1:]],
             "returncode":r.returncode,
             "seconds":round(time.perf_counter()-start,6)}
    if name=="unit_tests":
        m=re.search(r"Ran (\d+) tests",r.stdout)
        receipt["tests_run"]=int(m.group(1)) if m else None
    receipts.append(receipt)
    logs.append(f"## {name}\n{r.stdout}\n")
    print(f"{name}: {'passed' if r.returncode==0 else 'FAILED'}",flush=True)
    if r.returncode:break
passed=len(receipts)==len(jobs) and all(r["returncode"]==0 for r in receipts)
if passed:
    with (OUT/"operation_counts.csv").open(newline="") as f:
        rows=list(csv.DictReader(f))
    non_work={"base_vertices","subdivision","static_rmq_cells","preprocessing_seconds"}
    keys=[key for key in rows[0] if key not in non_work]
    same=all(all(row[key]==rows[0][key] for key in keys) for row in rows)
    receipts.append({"name":"subdivision_counter_equality",
                     "status":"passed" if same else "failed",
                     "compared_fields":keys})
    passed=passed and same
report={"status":"passed" if passed else "failed",
        "python":platform.python_version(),"checks":receipts,
        "scope":"Finite semantic and operation-count validation; no top-tree latency benchmark."}
(OUT/"validation_report.json").write_text(json.dumps(report,indent=2)+"\n")
(OUT/"validation_output.txt").write_text("\n".join(logs))
print(json.dumps(report,indent=2))
raise SystemExit(0 if passed else 1)
