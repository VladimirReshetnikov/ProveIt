"""Replay the finite examples, and optionally the Lean object derivations."""
from pathlib import Path
import argparse
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
EXACT = (
    "checks/averaged_selector.py",
    "analytic/weber_cycle.py",
    "analytic/midpoint_replay.py",
    "checks/local_isometry.py",
    "checks/ideal_cover.py",
    "spine/plucker.py",
    "spine/rank.py",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="also build with Lean 4.32.0")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    scripts = EXACT + (("native/replay.py",) if args.lean else ())
    for script in scripts:
        print(f"\n{script}", flush=True)
        subprocess.run([sys.executable, "-B", str(ROOT / script)], cwd=ROOT, check=True)
    print("\nAll requested replays passed.")


if __name__ == "__main__":
    main()
