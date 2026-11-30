"""Replay the finite integer and rational calculations shipped with this paper."""
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run with assertions enabled")
tasks=[
    ("Endpoint arithmetic",["arithmetic/sieve.py"]),
    ("Polynomial inverse search",["arithmetic/inverse_scan.py"]),
    ("Truncated local rings",["local/descent_replay.py"]),
    ("Period coefficients",["period/check_period.py"]),
    ("Codimension determinant price",["determinant/check_price.py"]),
    ("Boundary windings and margins",["boundary/critical_strip.py","--check","boundary/cells.json"]),
]
for title,cmd in tasks:
    print(title,flush=True)
    subprocess.run([sys.executable,"-B",*cmd],cwd=root,check=True)
print("All finite replays passed.",flush=True)
