"""Reproduce the independent checks; no external Python packages required."""
from pathlib import Path
import json
import subprocess
import sys
import time


def main():
    root = Path(__file__).resolve().parents[1]
    results = root / "results"
    results.mkdir(exist_ok=True)
    commands = [
        ("algebra", [sys.executable, "code/test_algebra.py"]),
        ("rope", [sys.executable, "-m", "unittest", "discover", "-s", "code",
                  "-p", "test_rope.py", "-v"]),
        ("static", [sys.executable, "code/test_static.py", "--output",
                    "results/static_checks.json"]),
        ("registration", [sys.executable, "code/test_registration.py", "--report",
                          "results/registration_checks.json"]),
    ]
    records = []
    for name, command in commands:
        print("Checking " + name, flush=True)
        start = time.perf_counter()
        proc = subprocess.run(command, cwd=root, capture_output=True, text=True)
        elapsed = time.perf_counter() - start
        (results / (name + "_test_log.txt")).write_text(proc.stdout + proc.stderr)
        record = {"suite": name, "returncode": proc.returncode, "seconds": elapsed}
        records.append(record)
        if name == "algebra" and proc.returncode == 0:
            payload = json.loads(proc.stdout.strip().splitlines()[-1])
            (results / "algebra_checks.json").write_text(json.dumps(payload, indent=2) + "\n")
        if proc.returncode:
            print(proc.stdout)
            print(proc.stderr, file=sys.stderr)
            break
        print(name + ": passed", flush=True)
    passed = len(records) == len(commands) and all(x["returncode"] == 0 for x in records)
    report = {"passed": passed, "python": sys.version, "suites": records}
    (results / "reproduction_run.json").write_text(json.dumps(report, indent=2) + "\n")
    raise SystemExit(0 if passed else 1)


if __name__ == "__main__":
    main()
