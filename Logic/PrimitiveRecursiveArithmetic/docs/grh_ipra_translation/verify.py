"""Replay every finite check and proof artifact of the report.

Run from any directory with Python 3.10 or later:

    python3 -B verify.py              # scalar proofs and all exact checks
    python3 -B verify.py --lean       # also elaborate the Lean files (Lean 4.32.0)
    python3 -B verify.py --artifacts  # also run the replays under artifacts/part-1 ... part-11

With --artifacts and --lean together, each artifact runner also performs its
own Lean builds, one after another (never in parallel).

Only the Python standard library is used. Each script runs in its own
directory, so the relative paths inside the scripts are unchanged.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent

# Scalar proofs in the repository's native format, each replayed against the
# unmodified upstream checker together with damaged negative controls.
NATIVE = (
    "formal/native/verify_exponents.py",
    "formal/native/replay_affine_blocks.py",
    "formal/native/replay_packet.py",
)

# Exact finite checks, grouped by the chapter whose arguments they illustrate.
CHECKS = (
    "code/endpoint/endpoint_checks.py",
    "code/endpoint/polynomial_rectangle.py",
    "code/endpoint/contour_budget.py",
    "code/endpoint/split_certificate.py",
    "code/analytic/cyclotomic_margin.py",
    "code/analytic/twist_budget.py",
    "code/analytic/window_bounds.py",
    "code/analytic/level_windows.py",
    "code/disk/attachment_evaluator.py",
    "code/disk/disk_certificate.py",
    "code/disk/mesh_witness.py",
    "code/arithmetic/arithmetic_checks.py",
    "code/arithmetic/cm_seven.py",
    "code/arithmetic/resonance.py",
    "code/theta/projector_cost.py",
    "code/theta/translate_trace.py",
    "code/theta/twist_precision.py",
    "code/theta/local_combination.py",
)


def run(args, cwd, env=None):
    print(" ".join(map(str, args)), f"  [in {Path(cwd).relative_to(ROOT)}]", flush=True)
    subprocess.run(args, cwd=cwd, env=env, check=True)


def run_script(relative):
    path = ROOT / relative
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONUTF8": "1"}
    run([sys.executable, "-B", path.name], path.parent, env)


def run_lean(lean):
    lean_dir = ROOT / "formal" / "lean"
    run([lean, "--version"], lean_dir)
    run([lean, "PinnedPacket.lean"], lean_dir)
    with tempfile.TemporaryDirectory() as directory:
        env = os.environ.copy()
        env["LEAN_PATH"] = directory + os.pathsep + env.get("LEAN_PATH", "")
        out = Path(directory)
        run([lean, "-o", out / "ClosedAdapter.olean", "ClosedAdapter.lean"], lean_dir)
        run([lean, "-o", out / "ObjectEndpoint.olean", "ObjectEndpoint.lean"], lean_dir, env)
        run([lean, "-o", out / "PacketEndpoint.olean", "PacketEndpoint.lean"], lean_dir, env)
        run([lean, "OptionalRoot.lean"], lean_dir, env)


# Each artifact bundle has its own runner; its paths are relative to the bundle.
ARTIFACTS = tuple(f"artifacts/part-{n}" for n in range(1, 12))


def run_artifacts(lean, lean_bin):
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONUTF8": "1", "LEAN": lean_bin}
    for bundle in ARTIFACTS:
        args = [sys.executable, "-B", "verify.py"]
        if lean:
            # Part 1 has no Lean step; part 6 takes the executable as an argument.
            if bundle.endswith("part-7"):
                pass  # part 7 has no Lean option; its kernel transcripts are recorded
            elif bundle.endswith(("part-8", "part-9", "part-10", "part-11")):
                # Their Lean replays need a checkout of their own pinned revision:
                # part 8: verify.py --only-lean --repo <checkout at 36001bdd36a7>;
                # part 9: verify_lean.py <checkout at e34eaa298ffa>;
                # part 10: verify_lean.py <checkout at 2d326cea3c0e>;
                # part 11: kernel/verify_lean.py <checkout at c1fcbc2065fd>.
                pass
            elif bundle.endswith("part-6"):
                args += ["--standalone", "--lean", lean_bin]
            elif not bundle.endswith("part-1"):
                args.append("--lean")
        print(f"\n== {bundle}", flush=True)
        run(args, ROOT / bundle, env)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lean", action="store_true", help="also elaborate formal/lean")
    parser.add_argument("--lean-bin", default="lean", help="Lean 4.32.0 executable")
    parser.add_argument("--artifacts", action="store_true",
                        help="also run the replays of artifacts/part-1 ... part-11")
    args = parser.parse_args()
    for relative in NATIVE + CHECKS:
        print(f"\n== {relative}", flush=True)
        run_script(relative)
    if args.lean:
        print("\n== formal/lean", flush=True)
        run_lean(args.lean_bin)
    if args.artifacts:
        run_artifacts(args.lean, args.lean_bin)
    print("\nAll requested checks passed.")


if __name__ == "__main__":
    main()
