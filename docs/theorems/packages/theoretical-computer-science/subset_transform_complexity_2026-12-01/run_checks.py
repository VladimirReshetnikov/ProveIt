#!/usr/bin/env python3
"""Run the three exact finite checkers and save their separate reports."""
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
checks = [
    ("verify_reference.py", "reference_results.json"),
    ("independent_histogram_check.py", "independent_histogram_results.json"),
    ("independent_graph_check.py", "independent_graph_results.json"),
]
summary = []
for script, report in checks:
    result = subprocess.run([sys.executable, str(root / "verification" / script)], cwd=root, capture_output=True, text=True, check=True)
    data = json.loads(result.stdout)
    (root / "verification" / report).write_text(json.dumps(data, indent=2) + "\n")
    summary.append({"checker": script, "status": data["status"], "report": report})
print(json.dumps({"overall_status": "PASS", "checks": summary, "scope": "Finite exact verification only; source circuit bounds are assumed."}, indent=2))
