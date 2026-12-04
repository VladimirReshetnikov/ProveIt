"""Reproduce CDFBridge's delivered validation and operation-count evidence."""
from __future__ import annotations

import argparse
import hashlib
import json
import platform
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def run(args: list[str]) -> subprocess.CompletedProcess[str]:
    print("Running:", " ".join(args), flush=True)
    result = subprocess.run(args, cwd=ROOT, text=True, capture_output=True)
    if result.returncode:
        sys.stdout.write(result.stdout)
        sys.stderr.write(result.stderr)
        raise SystemExit(result.returncode)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="also compile the paper with Tectonic")
    parser.add_argument("--skip-figures", action="store_true", help="skip Matplotlib figure generation")
    args = parser.parse_args()
    (ROOT / "results").mkdir(exist_ok=True)
    source_hash = hashlib.sha256((ROOT / "src" / "cdfbridge.py").read_bytes()).hexdigest()

    main_run = run([sys.executable, "tests/test_cdfbridge.py"])
    combined = main_run.stderr + main_run.stdout
    (ROOT / "experiments" / "validation_log.txt").write_text(combined)
    tests_match = re.search(r"Ran (\d+) tests", combined)
    pairs_match = re.search(r"Exact version-pair comparisons checked:\s*(\d+)", combined)
    if not tests_match or not pairs_match:
        raise RuntimeError("test receipt could not be parsed")
    main_receipt = {
        "python": platform.python_version(),
        "test_cases": int(tests_match.group(1)),
        "exact_version_pair_comparisons": int(pairs_match.group(1)),
        "failures": 0, "errors": 0,
        "random_seed": 20261203, "random_branching_updates": 350,
        "persistent_replays": 100, "outcome": "PASS",
        "source_sha256": source_hash,
        "command": "python tests/test_cdfbridge.py",
    }
    (ROOT / "experiments" / "validation.json").write_text(json.dumps(main_receipt, indent=2) + "\n")

    independent = run([sys.executable, "tests/independent_audit.py"])
    audit = json.loads(independent.stdout)
    if audit["status"] != "passed" or audit["source_sha256"] != source_hash:
        raise RuntimeError("independent audit did not validate the current implementation")
    (ROOT / "results" / "independent_audit.json").write_text(json.dumps(audit, indent=2, sort_keys=True) + "\n")

    counts = run([sys.executable, "experiments/operation_counts.py"])
    (ROOT / "results" / "operation_counts_log.txt").write_text(counts.stdout + counts.stderr)
    counter_data = json.loads((ROOT / "experiments" / "operation_counts.json").read_text())
    if not args.skip_figures:
        figures = run([sys.executable, "experiments/make_figures.py"])
        print(figures.stdout.strip(), flush=True)

    compiler = None
    if args.pdf:
        if not shutil.which("tectonic"):
            raise RuntimeError("Tectonic is required for --pdf; the delivered PDF is already compiled")
        compiler = run(["tectonic", "--version"]).stdout.strip()
        built = run(["tectonic", "--keep-logs", "paper/cdfbridge.tex"])
        (ROOT / "results" / "latex_build_log.txt").write_text(built.stdout + built.stderr)
        if not (ROOT / "paper" / "cdfbridge.pdf").is_file():
            raise RuntimeError("compiler did not produce paper/cdfbridge.pdf")

    receipt = {
        "status": "passed",
        "source_sha256": source_hash,
        "python": platform.python_version(),
        "main_test_cases": main_receipt["test_cases"],
        "main_exact_pairs": main_receipt["exact_version_pair_comparisons"],
        "independent_exact_pairs": audit["independent_exact_comparisons"],
        "total_exact_pairs": main_receipt["exact_version_pair_comparisons"] + audit["independent_exact_comparisons"],
        "independent_zero_total_rejections": audit["zero_total_rejections"],
        "experiment_rows": len(counter_data["records"]),
        "figures_regenerated": not args.skip_figures,
        "pdf_recompiled": args.pdf,
        "compiler": compiler,
        "structural_counts_are_not_timings": True,
    }
    (ROOT / "results" / "reproduction.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2), flush=True)


if __name__ == "__main__":
    main()
