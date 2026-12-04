"""Run all exact checks and write reproducible verification receipts."""
from __future__ import annotations
import hashlib
import io
import json
from pathlib import Path
import platform
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
import test_ratio_bridge as checks


def main():
    checks.EXACT_CHECKS.clear()
    log = io.StringIO()
    suite = unittest.defaultTestLoader.loadTestsFromModule(checks)
    result = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
    counters = dict(sorted(checks.EXACT_CHECKS.items()))
    receipt = {
        "passed": result.wasSuccessful(), "tests_run": result.testsRun,
        "failures": len(result.failures), "errors": len(result.errors),
        "python_version": platform.python_version(),
        "method": "Exact Fraction oracles; exhaustive symbolic Bernoulli path enumeration; no statistical acceptance criteria",
        "counters": counters,
        "implementation_sha256": hashlib.sha256((ROOT / "code/ratio_bridge.py").read_bytes()).hexdigest(),
        "tests_sha256": hashlib.sha256((ROOT / "code/test_ratio_bridge.py").read_bytes()).hexdigest(),
    }
    (ROOT / "results").mkdir(exist_ok=True)
    (ROOT / "results/verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    transcript = log.getvalue() + "\nExact verification counters:\n" + "".join(
        f"  {key}: {value}\n" for key, value in counters.items())
    (ROOT / "results/verification.txt").write_text(transcript)
    print(transcript)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
