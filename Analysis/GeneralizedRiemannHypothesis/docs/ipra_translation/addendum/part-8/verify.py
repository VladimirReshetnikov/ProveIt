"""Regenerate all finite certificates and compare the analytic record exactly."""
from pathlib import Path
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
if sys.flags.optimize:
    raise RuntimeError("Run without -O; finite replays use assertions.")


def replay(rel):
    p = subprocess.run([sys.executable,"-B",str(HERE/rel)], cwd=HERE,
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise RuntimeError(p.stderr or p.stdout)
    return p.stdout.strip()


def main():
    records = json.loads(replay("analytic/box_jet.py"))
    if records != json.loads((HERE/"analytic/box_jet.json").read_text()):
        raise ValueError("Analytic cover record disagrees")
    print(f"Analytic evaluator: {len(records)} characters, {sum(r['leaves'] for r in records)} accepted closed rectangles, minimum numerator {min(r['certified_lower_1024'] for r in records)} / 1024.")
    for rel in ["kernel/factor_replay.py","source/paired_jets.py","coupled/check.py",
                "coupled/check_charts.py","coupled/check_heights.py"]:
        print(rel,flush=True)
        print(replay(rel),flush=True)
    print("PASS: all finite replays.")

if __name__ == "__main__":
    main()
