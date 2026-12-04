#!/usr/bin/env python3
"""Reproduce the review's ledger extracts and topic file counts.

Usage: python3 extract_ledgers.py /path/to/ProveIt /path/to/evidence

grh_obligations.json contains the 11 grouped status rows in Derivations'
current GRH ledger. It is not the integrated paper's separate 21-entry TSV.
Number-theory statuses are source-ledger classifications, not a new proof audit.
Topic counts enumerate tracked Lean files, not completed theorem counts.
history_milestones.csv and history_milestones.json are curated review judgments;
this script neither generates nor changes them.
"""
import argparse
from collections import Counter
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

from _snapshot import PIN, require_snapshot


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    repo = require_snapshot(args.repository)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    base = Path("Logic/PrimitiveRecursiveArithmetic/Derivations")

    number_path = base / "NUMBER-THEORY-CLAIMS.md"
    number_rows = []
    chapter = ""
    pattern = re.compile(r"^\| `([^`]+)`.*? \| \*\*(Derived|Partial|Open)\*\* \|")
    for line_number, line in enumerate((repo / number_path).read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("## "):
            chapter = line[3:].strip()
        match = pattern.match(line)
        if match:
            number_rows.append({
                "line": line_number,
                "id": match.group(1),
                "status": match.group(2),
                "chapter": chapter,
            })
    number_summary = dict(Counter(row["status"] for row in number_rows))
    if len(number_rows) != 106 or len({r["id"] for r in number_rows}) != 106:
        raise SystemExit("Expected 106 uniquely identified number-theory rows at the reviewed pin.")
    if number_summary != {"Derived": 75, "Partial": 23, "Open": 8}:
        raise SystemExit("Unexpected number-theory classifications; inspect the extraction.")

    grh_path = base / "GRH-CLAIMS.md"
    grh_rows = []
    in_obligations = False
    for line_number, line in enumerate((repo / grh_path).read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("## "):
            in_obligations = line == "## Obligations"
            continue
        if not in_obligations or not line.startswith("| "):
            continue
        cells = [cell.strip() for cell in line.strip().strip("|").split("|", 2)]
        if len(cells) != 3 or cells[0] == "Id":
            continue
        grh_rows.append({
            "line": line_number,
            "id": cells[0],
            "goal": cells[1],
            "status_text": cells[2],
        })
    if len(grh_rows) != 11 or len({r["id"] for r in grh_rows}) != 11:
        raise SystemExit("Expected 11 uniquely identified grouped GRH status rows at the reviewed pin.")

    lean_path = base / "Lean/IPRADerivations"
    tracked = subprocess.check_output(
        ["git", "-C", str(repo), "ls-files", "-z", "--", lean_path.as_posix()],
        text=True,
        encoding="utf-8",
    ).split("\0")
    topics = {"Analysis": Counter(), "AnalyticNumberTheory": Counter()}
    for filename in tracked:
        if not filename.endswith(".lean"):
            continue
        parts = PurePosixPath(filename).relative_to(lean_path.as_posix()).parts
        if len(parts) >= 3 and parts[0] in topics:
            topics[parts[0]][parts[1]] += 1
    topic_counts = {
        area: dict(sorted(counts.items(), key=lambda item: (-item[1], item[0])))
        for area, counts in topics.items()
    }
    if {area: sum(counts.values()) for area, counts in topic_counts.items()} != {
        "Analysis": 3598, "AnalyticNumberTheory": 2038
    }:
        raise SystemExit("Unexpected topic totals at the reviewed pin; inspect the tracked-file enumeration.")

    outputs = {
        "number_theory_claims.json": {"summary": number_summary, "rows": number_rows},
        "grh_obligations.json": grh_rows,
        "topic_counts.json": topic_counts,
    }
    for filename, data in outputs.items():
        (out / filename).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    provenance = {
        "snapshot": PIN,
        "generated_files": {
            "number_theory_claims.json": {
                "source": number_path.as_posix(),
                "scope": "106 source-ledger classifications; not an independent theorem verification.",
            },
            "grh_obligations.json": {
                "source": grh_path.as_posix(),
                "scope": "11 grouped current-ledger status rows, not the integrated paper's separate 21-entry obligation table.",
            },
            "topic_counts.json": {
                "source": lean_path.as_posix(),
                "scope": "Tracked Lean files grouped by immediate topic within Analysis and AnalyticNumberTheory.",
            },
        },
        "curated_files_not_regenerated": {
            "history_milestones.csv": "Manually selected commits with review assessments.",
            "history_milestones.json": "The same curated milestone judgments in JSON form.",
        },
    }
    (out / "ledger_extraction.json").write_text(json.dumps(provenance, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "snapshot": PIN,
        "number_theory_rows": len(number_rows),
        "number_theory_summary": number_summary,
        "grh_grouped_status_rows": len(grh_rows),
        "topic_totals": {area: sum(counts.values()) for area, counts in topic_counts.items()},
        "output": str(out),
    }, indent=2))


if __name__ == "__main__":
    main()
