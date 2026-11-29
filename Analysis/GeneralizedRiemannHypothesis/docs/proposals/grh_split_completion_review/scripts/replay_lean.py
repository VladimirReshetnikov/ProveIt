#!/usr/bin/env python3
"""Check the three isolated review modules against the pinned Mathlib.

The Mathlib checkout must have its dependency oleans available. Build the
imports with Lake first (instructions in README.md). An optional --cache-root
allows an already-prepared complete overlay of Mathlib build artifacts.
Compilation outputs are temporary; this does not build the GRH development.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ROOT = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--mathlib", type=Path, required=True)
parser.add_argument("--lean", type=Path, required=True)
parser.add_argument("--checker", type=Path)
parser.add_argument("--cache-root", type=Path)
parser.add_argument("--output", type=Path, default=ROOT / "evidence/lean_verification.json")
args = parser.parse_args()
mathlib = args.mathlib.resolve()
rev = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
if rev != REV:
    raise SystemExit(f"Mathlib revision mismatch: expected {REV}, found {rev}")
lean = args.lean.resolve()
version = subprocess.check_output([str(lean), "--version"], text=True).strip()
if not version.startswith("Lean (version 4.35.0,"):
    raise SystemExit(f"Lean version mismatch: {version}")
modules = ["SplitCompletion", "FilteredFactor", "KillingPolynomialsDegreeCut"]
records = []
with tempfile.TemporaryDirectory(prefix="grh_split_completion_replay_") as tmp:
    search = [Path(tmp), (args.cache_root.resolve() if args.cache_root else mathlib / ".lake/build/lib/lean")]
    search += sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(map(str, search))
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    operations = [(name, "lean") for name in modules]
    if args.checker:
        operations += [(name, "leanchecker") for name in modules]
    for name, operation in operations:
        cmd = ([str(lean), "-o", str(Path(tmp) / f"{name}.olean"), str(ROOT / "lean" / f"{name}.lean")]
               if operation == "lean" else [str(args.checker.resolve()), name])
        run = subprocess.run(cmd, cwd=ROOT / "lean", env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        records.append({"module": name, "operation": operation, "exit_code": run.returncode,
                        "output": run.stdout})
        print(f"{operation} {name}: exit {run.returncode}", flush=True)
        if run.stdout:
            print(run.stdout, end="", flush=True)
        if run.returncode:
            break
report = {
    "scope": "Isolated review lemmas only; no integrated ProveIt or RH/GRH build.",
    "checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "lean_version": version,
    "mathlib_commit": rev,
    "source_sha256": {f"lean/{n}.lean": hashlib.sha256((ROOT / "lean" / f"{n}.lean").read_bytes()).hexdigest()
                      for n in modules},
    "records": records,
}
args.output.parent.mkdir(parents=True, exist_ok=True)
args.output.write_text(json.dumps(report, indent=2) + "\n")
if any(r["exit_code"] for r in records):
    raise SystemExit(1)
print("All requested isolated checks passed.")
