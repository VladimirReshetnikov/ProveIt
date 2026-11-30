"""Replay all independent arithmetic checks and native proof checks."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
scripts = ["code/packet_envelopes.py", "code/exact_scale_selector.py",
           "code/phase_replay.py", "code/local_budget.py", "code/c1_ray_fixture.py", "code/correlation_minor.py",
           "native/replay_weighted.py"]
for name in scripts:
    print(f"\n{name}", flush=True)
    subprocess.run([sys.executable, "-B", str(root/name)], cwd=root, check=True)
print("\nAll listed checks passed.")
