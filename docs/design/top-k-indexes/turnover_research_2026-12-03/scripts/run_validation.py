#!/usr/bin/env python3
"""Run the independent test suites and save a concise, source-linked receipt."""
from pathlib import Path
import hashlib
import json
import platform
import sys
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
CODE = ROOT / "code"
OUT = ROOT / "results"
OUT.mkdir(exist_ok=True)
sys.path.insert(0, str(CODE))
started = time.perf_counter()
suite = unittest.defaultTestLoader.discover(str(CODE), pattern="test_*.py")
with (OUT / "combined_tests.log").open("w", encoding="utf-8") as log:
    result = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
receipt = {
    "python": platform.python_version(),
    "tests_run": result.testsRun,
    "successful": result.wasSuccessful(),
    "failures": len(result.failures),
    "errors": len(result.errors),
    "elapsed_seconds": round(time.perf_counter() - started, 6),
    "source_sha256": {
        p.name: hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(CODE.glob("*.py"))
    },
    "scope": "Finite exact-oracle and structural checks; no formal verification.",
}
(OUT / "combined_tests.json").write_text(
    json.dumps(receipt, indent=2) + "\n", encoding="utf-8"
)
print(json.dumps({k: v for k, v in receipt.items() if k != "source_sha256"}))
if not result.wasSuccessful():
    print((OUT / "combined_tests.log").read_text())
    sys.exit(1)
