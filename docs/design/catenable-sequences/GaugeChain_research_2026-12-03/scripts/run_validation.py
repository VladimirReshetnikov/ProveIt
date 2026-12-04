"""Run meaningful semantic/algebra tests and preserve exact run output."""
from pathlib import Path
import json
import platform
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]


def main():
    artifacts = ROOT / "artifacts"
    artifacts.mkdir(exist_ok=True)
    jobs = [
        "tests/independent_validation.py",
        "tests/graded_moments.py",
        "examples/affine_drift.py",
        "src/demo.py",
    ]
    runs = []
    logs = []
    independent = None
    for job in jobs:
        started = time.perf_counter()
        result = subprocess.run([sys.executable, job], cwd=ROOT, text=True,
                                capture_output=True, check=False)
        elapsed = time.perf_counter() - started
        logs.append(f"COMMAND: {sys.executable} {job}\nEXIT: {result.returncode}\n"
                    f"STDOUT:\n{result.stdout}\nSTDERR:\n{result.stderr}\n")
        runs.append({"script": job, "exit_code": result.returncode,
                     "elapsed_seconds": round(elapsed, 6)})
        for line in result.stdout.splitlines():
            if line.startswith("INDEPENDENT_VALIDATION="):
                independent = json.loads(line.split("=", 1)[1])
        if result.returncode:
            (artifacts / "validation.log").write_text("\n".join(logs))
            raise SystemExit(f"Validation failed: {job}; see artifacts/validation.log")
    summary = {"all_passed": True, "python": platform.python_version(),
               "platform": platform.platform(), "runs": runs,
               "independent_validation": independent}
    (artifacts / "validation.log").write_text("\n".join(logs))
    (artifacts / "validation_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    if independent is not None:
        (artifacts / "independent_validation_results.json").write_text(
            json.dumps(independent, indent=2, sort_keys=True) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
