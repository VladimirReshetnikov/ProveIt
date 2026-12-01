"""Replay the finite checks, and optionally all new Lean object proofs."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
NUMERICAL = (
    "cert/examples.py", "analytic/replay.py", "analytic/complex_disks.py",
    "spectral/translate_words.py", "flags/replay.py", "comparison/check_costs.py",
)
DIRECT = (
    ("analytic/FiniteCauchy.lean", "analytic/finite-cauchy-audit.txt"),
    ("analytic/LegendreGram.lean", "analytic/legendre-gram-audit.txt"),
    ("flags/FlagIdentities.lean", "flags/flag-kernel-audit.txt"),
    ("comparison/SignedComparison.lean", "comparison/kernel-audit.txt"),
)


def run(args, cwd):
    print("Running", next(Path(x).name for x in args if str(x).endswith(".py")), flush=True)
    subprocess.run(args, cwd=cwd, check=True)


def check_lean(repo, lake):
    subprocess.run([lake, "build", *[
        "IPRADerivations.Core."+m+":olean" for m in ("Gcd","Integers","CommonLemmas","BoundedSums")
    ]],cwd=repo,check=True)
    for src, expected in DIRECT:
        proc = subprocess.run([lake,"env","lean","-s","65536",str(BASE/src)],
                              cwd=repo, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        if "sorryAx" in proc.stdout or "declaration uses 'sorry'" in proc.stdout:
            raise ValueError(f"Proof placeholder in {src}")
        actual = sorted(line for line in proc.stdout.splitlines() if "depends on axioms" in line)
        reference = sorted(line for line in (BASE/expected).read_text().splitlines() if "depends on axioms" in line)
        if not reference or actual != reference:
            raise ValueError(f"Audit mismatch for {src}")
    run([sys.executable,"-B",str(BASE/"cert/replay.py"),str(repo),"--lake",lake],BASE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo",type=Path, help="pinned ProveIt checkout with configured Lake dependencies")
    parser.add_argument("--lake",default="lake",help="Lake executable")
    parser.add_argument("--only-lean",action="store_true",help="skip the finite Python examples")
    args = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Replays require assertions enabled.")
    if args.only_lean and not args.repo:
        parser.error("--only-lean requires --repo")
    if not args.only_lean:
        for name in NUMERICAL:
            run([sys.executable,"-B",str(BASE/name)],BASE)
    if args.repo:
        check_lean(args.repo.resolve(),args.lake)
    print("All requested replays passed.")


if __name__ == "__main__":
    main()
