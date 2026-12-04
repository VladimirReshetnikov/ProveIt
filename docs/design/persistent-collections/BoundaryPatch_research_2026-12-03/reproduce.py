#!/usr/bin/env python3
"""Run the complete exact checks and deterministic count experiment."""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import platform
import subprocess
import sys

ROOT = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plots", action="store_true", help="also regenerate the plots (Matplotlib required)")
    args = parser.parse_args()
    results = ROOT / "results"
    results.mkdir(exist_ok=True)
    commands = [
        [sys.executable, "-m", "unittest", "discover", "-s", "tests", "-v"],
        [sys.executable, "example.py"],
        [sys.executable, "experiments/scaling.py"],
    ]
    if args.plots:
        commands.append([sys.executable, "experiments/plot_scaling.py"])
    records = []
    with (results / "reproduction.log").open("w") as log:
        for command in commands:
            print("Running:", " ".join(command), flush=True)
            result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
            output = result.stdout + result.stderr
            log.write("$ " + " ".join(command) + "\n" + output + "\n")
            log.flush()
            print(output, end="", flush=True)
            records.append({"command": command[1:], "exit_code": result.returncode})
            if result.returncode:
                raise SystemExit(result.returncode)
    source_hashes = {}
    for path in sorted((ROOT / "src").glob("*.py")):
        source_hashes[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
    summary = {
        "status": "PASS",
        "utc_time": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "python": platform.python_version(),
        "platform": platform.platform(),
        "validation_groups": 11,
        "exhaustive_bit_masks": 511,
        "exhaustive_mask_splices": 21504,
        "exhaustive_binary_references": sum(2**n for n in range(5)),
        "exhaustive_reference_current_pairs": sum(6**n for n in range(5)),
        "exhaustive_interval_paints": sum(6**n*(n+1)*(n+2)//2*3 for n in range(5)),
        "exhaustive_interval_restores": sum(6**n*(n+1)*(n+2)//2 for n in range(5)),
        "branching_array_edits": 6000,
        "counted_scaling_cases": 55,
        "source_sha256": source_hashes,
        "commands": records,
    }
    (results / "validation_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("All validation groups, example assertions, and 55 counted cases passed.")

if __name__ == "__main__":
    main()

