#!/usr/bin/env python3
"""Inventory source packets and explicit current source mappings.

Usage: python3 inventory_docs.py /path/to/ProveIt /path/to/output-directory

Reads tracked files only. A source mapping is not a completeness claim.
"""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re
import subprocess
from _snapshot import require_snapshot


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    repo = require_snapshot(args.repository)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    base = repo / "Logic/PrimitiveRecursiveArithmetic"
    source_lines = (base / "docs/proofs/README.md").read_text().splitlines()
    current_lines = (base / "Derivations/README.md").read_text().splitlines()
    progress_lines = (base / "Derivations/PROGRESS.md").read_text().splitlines()
    progress = {}
    in_inventory = False
    all_inventory_rows = 0
    for i, line in enumerate(progress_lines, 1):
        if line == "## Packet inventory":
            in_inventory = True
            continue
        if in_inventory and line.startswith("## "):
            in_inventory = False
        if not in_inventory or not line.startswith("| "):
            continue
        if line.startswith("| Packet") or line.startswith("| ---"):
            continue
        all_inventory_rows += 1
        match = re.match(r"\| \[([^]]+)\]\(../docs/proofs/([^)]*)\)", line)
        if match:
            progress[match.group(2).rstrip("/")] = (i, line)
    rows = []
    pattern = re.compile(
        r"\| \[`([^`]+)`\]\(([^)]+)\) \| (.*?) \| (.*?) \| (.*) \| (\d+) \| (\d+) \|$"
    )
    for i, line in enumerate(source_lines, 1):
        match = pattern.match(line)
        if not match:
            continue
        _, relative, arrival, _, claim, placed, omitted = match.groups()
        relative = relative.rstrip("/")
        source = f"../docs/proofs/{relative}/"
        mappings = []
        for current_line in current_lines:
            if source in current_line:
                module = re.match(r"\| \[`([^`]+)`\]", current_line)
                if module:
                    mappings.append(module.group(1))
        current_progress = progress.get(relative)
        rows.append({
            "packet": relative,
            "arrival": arrival,
            "claim": claim,
            "placed": int(placed),
            "omitted": int(omitted),
            "source_line": i,
            "current_readme_rows": len(mappings),
            "mapped_modules": ";".join(mappings),
            "progress_line": current_progress[0] if current_progress else "",
            "progress_row": current_progress[1] if current_progress else "",
        })
    if not rows:
        raise SystemExit("No packet rows parsed; inspect source format.")
    with (out / "docs_packet_inventory.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    tracked = subprocess.check_output(
        ["git", "ls-files", "Logic/PrimitiveRecursiveArithmetic/docs"], cwd=repo, text=True
    ).splitlines()
    summary = {
        "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip(),
        "tracked_docs_files": len(tracked),
        "packet_count": len(rows),
        "packet_area_counts": dict(Counter(r["packet"].split("/")[0] for r in rows)),
        "placed_packet_files": sum(r["placed"] for r in rows),
        "omitted_archive_members": sum(r["omitted"] for r in rows),
        "current_source_mapping_rows": sum(r["current_readme_rows"] for r in rows),
        "packets_with_explicit_current_mapping": sum(bool(r["current_readme_rows"]) for r in rows),
        "progress_table_rows": all_inventory_rows,
        "progress_linked_packet_rows": len(progress),
        "packets_without_explicit_current_mapping": [r["packet"] for r in rows if not r["current_readme_rows"]],
        "interpretation": "Mappings identify indexed provenance, not theorem counts or packet completeness.",
    }
    (out / "docs_inventory_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
