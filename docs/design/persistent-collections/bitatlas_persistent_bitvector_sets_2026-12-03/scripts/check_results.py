#!/usr/bin/env python3
"""Fail a reproduction command unless every requested test report passed."""
import json
import sys
from pathlib import Path

for name in sys.argv[1:]:
    path = Path(name)
    result = json.loads(path.read_text())
    if result.get("status") != "passed":
        raise SystemExit(f"Test report did not pass: {path}")
    print(f"{path.name}: passed ({result['assertions']:,} assertions)")
