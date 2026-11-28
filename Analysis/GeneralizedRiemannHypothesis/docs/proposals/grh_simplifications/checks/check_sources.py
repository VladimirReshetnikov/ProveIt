#!/usr/bin/env python3
"""Verify the pinned source snapshot and the report's source/dependency anchors.

Usage:
    python3 checks/check_sources.py --repo /path/to/ProveIt

The default audit directory is ../audit relative to this script. This is a
source-integrity/dependency audit, not a Lean build or mathematical proof check.
It reads the checkout only; it does not change files or access the network.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


PIN = "692a43ef4e7941ecea85df9c591ce2532eea1b97"
SRC = Path("Analysis/GeneralizedRiemannHypothesis/Lean/grh/src")
PROPOSALS = Path("Analysis/GeneralizedRiemannHypothesis/docs/proposals")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument(
        "--audit-dir", type=Path,
        default=Path(__file__).resolve().parent.parent / "audit",
    )
    args = parser.parse_args()
    repo = args.repo.resolve()
    audit = args.audit_dir.resolve()
    failures: list[str] = []

    revision = subprocess.run(
        ["git", "-C", str(repo), "rev-parse", "HEAD"],
        check=True, text=True, capture_output=True,
    ).stdout.strip()
    if revision != PIN:
        failures.append(f"HEAD is {revision}; required snapshot is {PIN}")

    files = json.loads((audit / "source_files.json").read_text())
    if files["commit"] != PIN:
        failures.append("Source-file manifest has an unexpected commit")
    for item in files["files"]:
        path = repo / item["path"]
        if not path.is_file():
            failures.append(f"Missing source file: {item['path']}")
            continue
        data = path.read_bytes()
        if sha256(data) != item["sha256"]:
            failures.append(f"Whole-file checksum changed: {item['path']}")

    proposal_files = json.loads((audit / "proposal_text_manifest.json").read_text())
    for item in proposal_files["files"]:
        path = repo / PROPOSALS / item["path"]
        if not path.is_file() or sha256(path.read_bytes()) != item["sha256"]:
            failures.append(f"Proposal text missing or changed: {item['path']}")
    screens = json.loads((audit / "candidate_overlap_search.json").read_text())
    for name, expression in screens["patterns"].items():
        pattern = re.compile(expression, re.IGNORECASE)
        actual = []
        for path in sorted((repo / PROPOSALS).rglob("*")):
            if path.is_file() and path.suffix.lower() in {".tex", ".md", ".txt"}:
                for i, line in enumerate(path.read_text(errors="replace").splitlines(), 1):
                    if pattern.search(line):
                        actual.append({"path": path.relative_to(repo).as_posix(),
                                       "line": i, "text": line})
        if actual != screens["results"][name]:
            failures.append(f"Proposal keyword screen changed: {name}")

    with (audit / "source_map.tsv").open(newline="") as handle:
        ranges = list(csv.DictReader(handle, delimiter="\t"))
    for item in ranges:
        path = repo / item["path"]
        if not path.is_file():
            continue
        start, end = int(item["start"]), int(item["end"])
        lines = path.read_bytes().splitlines(keepends=True)
        data = b"".join(lines[start - 1 : end])
        if end - start + 1 != int(item["physical_lines"]):
            failures.append(f"Bad range count in manifest: {item['id']}")
        if sha256(data) != item["sha256"]:
            failures.append(f"Source range changed: {item['id']}")
        if item["anchor"] and item["anchor"] not in data.decode("utf-8"):
            failures.append(f"Declaration/text anchor absent: {item['id']}")

    usage = json.loads((audit / "identifier_usage.json").read_text())
    all_sources = sorted((repo / SRC).rglob("*.lean"))
    source_lines = {
        path.relative_to(repo).as_posix(): path.read_text().splitlines()
        for path in all_sources
    }
    for identifier, expected in usage["identifiers"].items():
        pattern = re.compile(r"(?<!\w)" + re.escape(identifier) + r"(?!\w)")
        actual = [
            {"path": path, "line": i, "text": line}
            for path, lines in source_lines.items()
            for i, line in enumerate(lines, start=1)
            if pattern.search(line)
        ]
        if actual != expected:
            failures.append(f"Identifier usage changed: {identifier}")
            print(json.dumps({"identifier": identifier, "expected": expected,
                              "actual": actual}, ensure_ascii=False, indent=2))

    growth = [r for r in ranges if r["category"] == "analytic_growth_target"]
    growth_count = sum(int(r["physical_lines"]) for r in growth)
    expected_count = usage["checks"]["growth_target_physical_lines"]
    if growth_count != expected_count:
        failures.append(f"Growth-target range count {growth_count}, expected {expected_count}")
    three_lines_name = "norm_le_interp_of_mem_verticalClosedStrip'"
    call_count = len(usage["identifiers"][three_lines_name])
    if call_count != 2:
        failures.append(f"Expected two explicit three-lines calls; manifest has {call_count}")

    if failures:
        print("SOURCE AUDIT FAILED")
        for failure in failures:
            print(f"- {failure}")
        return 1
    print(f"PASS: commit {PIN}")
    print(f"PASS: {len(files['files'])} whole-file SHA-256 checks")
    print(f"PASS: {len(proposal_files['files'])} proposal-text SHA-256 checks and "
          f"{len(screens['patterns'])} reproducible keyword screens")
    print(f"PASS: {len(ranges)} anchored source ranges")
    print(f"PASS: exact uses of {len(usage['identifiers'])} identifiers across "
          f"{len(all_sources)} Lean source files")
    print(f"PASS: {call_count} explicit three-lines calls; "
          f"{growth_count} physical lines in the growth target ranges")
    print("These are source-audit results, not a Lean build or proof verification.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
