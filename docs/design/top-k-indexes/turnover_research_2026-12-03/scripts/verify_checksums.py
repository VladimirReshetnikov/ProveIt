#!/usr/bin/env python3
"""Verify the delivered manifest before rerunning generators or tests."""
from pathlib import Path
import hashlib
import sys

root = Path(__file__).resolve().parents[1]
manifest = root / "SHA256SUMS"
failures = []
count = 0
for line in manifest.read_text().splitlines():
    digest, name = line.split("  ", 1)
    path = root / name
    if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        failures.append(name)
    count += 1
if failures:
    print("Mismatched or missing files:", *failures, sep="\n")
    sys.exit(1)
print(f"Verified {count} packaged files.")
