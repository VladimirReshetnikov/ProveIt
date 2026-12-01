#!/usr/bin/env python3
"""Replay source and arithmetic checks. All paths are relative to the supplied roots."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run(directory, script, *args):
    command = [sys.executable, str(directory / script), *(str(arg) for arg in args)]
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    completed = subprocess.run(command, text=True, capture_output=True, env=env)
    if completed.returncode:
        raise SystemExit(f"{script} failed:\n{completed.stdout}\n{completed.stderr}")
    return completed.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--justrh", type=Path, help="optional original JustRH source")
    parser.add_argument("--snippet-lean", help="optional Lean executable for three standalone snippets")
    options = parser.parse_args()
    project = options.checkout
    if not (project / "Lean/grh").is_dir():
        project = project / "Analysis/GeneralizedRiemannHypothesis"
    guide = project / "docs/guide"
    notes = guide / "notes"
    lean = project / "Lean/grh"
    print(run(HERE, "verify_sources.py", project))
    print(run(notes, "check_sources.py", lean))
    if options.justrh:
        print(run(notes, "check_reconstruction.py", options.justrh))
    else:
        print("External JustRH anchor check omitted (--justrh was not supplied).")
    older = notes / "supplements"
    print(run(older / "part-3/checks", "compare_releases.py",
              "--guide-table", notes / "upstream-comparison.tsv"))
    print(run(older / "part-3/checks", "import_closure.py", lean))
    checks = [(notes, "check_examples.py"), (notes, "check_comparison.py")]
    for part, filenames in {
        1: ["examples.py"],
        2: ["check_arithmetic.py", "theta_checks.py", "filtered_columns.py", "local_corrections.py"],
        3: ["arithmetic_checks.py", "geometry_checks.py", "selmer_profiles.py"],
        4: ["run_examples.py"],
        5: ["run_examples.py"],
        6: ["examples.py"],
        7: ["arithmetic_checks.py", "check_theorem_c.py", "moments_and_ray.py", "check_endpoint.py"],
    }.items():
        checks.extend((older / f"part-{part}/checks", script) for script in filenames)
    for script in ("hecke_values.py", "hyperplane.py", "ray_and_slopes.py", "theta_examples.py"):
        checks.append((guide / "addendum/part-8/checks", script))
    for folder, script in checks:
        run(folder, script)
        print(f"PASS  {(folder / script).relative_to(guide)}")
    print("New mathematical checks")
    for script in ["frequency_checks.py", "selmer_check.py", "spectral_check.py", "shift_and_defect.py"]:
        print(f"{script}\n{run(HERE, script)}")
    if options.snippet_lean:
        compiler = options.snippet_lean
        print(subprocess.check_output([compiler, "--version"], text=True).strip())
        for snippet in ("part-3/checks/ProfileRank.lean", "part-6/checks/NumericalLemmas.lean",
                        "part-7/checks/ScalarBounds.lean"):
            result = subprocess.run([compiler, str(older / snippet)], check=True,
                                    capture_output=True, text=True)
            print(f"PASS  {snippet} (standalone)")
            if result.stdout.strip():
                print(result.stdout.strip())


if __name__ == "__main__":
    main()
