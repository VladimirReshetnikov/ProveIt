#!/usr/bin/env python3
"""Reproduce the source inventory and lexical interface audit.

Usage:
    python audit_sources.py --repo /path/to/ProveIt
    python audit_sources.py --repo /path/to/ProveIt --out /tmp/reproduced-audit

This is a read-only source audit. It does not elaborate Lean, check proofs,
infer semantic dependencies, or attest to the truth of any theorem.
Generated JSON is deterministic: it contains no clock time or absolute path.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import shutil
import subprocess
from collections import Counter
from pathlib import Path


PIN = "9728890ff07679e97537b5c8ff90a9c948f867b7"
GRH = Path("Analysis/GeneralizedRiemannHypothesis")
PROJECT = GRH / "Lean/grh"
SRC = PROJECT / "src"
PROPOSALS = GRH / "docs/proposals"
TARGET = SRC / "Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean"
HISTORICAL = PROPOSALS / "grh_finite_jet/artifacts/proposal_exclusions.tsv"

TEXT_SUFFIXES = {".tex", ".md", ".txt", ".tsv"}
KEY_FILES = {
    "target": [TARGET],
    "factorization_input": [SRC / "Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean"],
    "normalization": [
        SRC / "Lib/DiscreteSeries/Haar/CayleyChart.lean",
        SRC / "Lib/DiscreteSeries/Haar/TotalMass.lean",
    ],
    "external_consumers": [
        SRC / "Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean",
        SRC / "Lib/DiscreteSeries/FlenstedJensen/CasimirEigenfunction.lean",
    ],
    "main_reduction": [
        SRC / "New/Reduction/MainInequality.lean",
        SRC / "New/Reduction/OneSidedBound.lean",
        SRC / "New/Reduction/ShortAndEnough.lean",
        SRC / "New/Reduction/IntegralTargetForms.lean",
        SRC / "New/Main.lean",
        SRC / "Main.lean",
        SRC / "Statements.lean",
        PROJECT / "Challenge.lean",
    ],
    "build_configuration": [
        PROJECT / "lean-toolchain",
        PROJECT / "lakefile.toml",
        PROJECT / "lake-manifest.json",
    ],
}

HISTORICAL_AUDITS = [
    PROPOSALS / "grh_direct_convolution_2026-11-28/audit/proposal_audit.md",
    PROPOSALS / "grh_direct_convolution_2026-11-28/audit/proposal_audit_refresh_8a46c237.md",
    PROPOSALS / "grh_finite_jet/notes/proposal_history_review.md",
    PROPOSALS / "grh_finite_jet/notes/nonduplication_review.md",
    PROPOSALS / "grh_finite_jet/notes/final_freshness.md",
    PROPOSALS / "grh_simplifications/sections/proposal_inventory.tex",
]


def git(repo: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(repo), *args], check=True,
        capture_output=True, text=True, encoding="utf-8"
    ).stdout.strip()


def physical_lines(data: bytes) -> int:
    """LF-delimited physical lines; a final unterminated line counts once."""
    return data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))


def record(repo: Path, relative: Path, *, text: bool = False) -> dict:
    data = (repo / relative).read_bytes()
    result = {
        "path": relative.as_posix(),
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
    }
    if text:
        result["physical_lines"] = physical_lines(data)
    return result


def mask_comments_and_strings(text: str) -> str:
    """Mask Lean comments and strings while preserving positions/newlines.

    Handles nested /- ... -/, -- comments, ordinary escaped strings, and
    raw r#"..."# strings. It deliberately is not a complete Lean parser;
    it suffices for anchored declarations and literal name-use searches.
    """
    output = list(text)
    n = len(text)
    i = 0

    def blank(start: int, end: int) -> None:
        for k in range(start, end):
            if text[k] != "\n":
                output[k] = " "

    while i < n:
        if text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                end = n
            blank(i, end)
            i = end
        elif text.startswith("/-", i):
            start, depth = i, 1
            i += 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError("Unterminated Lean block comment")
            blank(start, i)
        else:
            # Raw strings have an r prefix and matching hash delimiters.
            raw = re.compile(r'r(#+)"').match(text, i) if text[i] == "r" else None
            if raw:
                start = i
                delimiter = '"' + raw.group(1)
                content = i + len(raw.group(0))
                end = text.find(delimiter, content)
                if end < 0:
                    raise ValueError("Unterminated Lean raw string")
                i = end + len(delimiter)
                blank(start, i)
            elif text[i] == '"':
                start = i
                i += 1
                closed = False
                while i < n:
                    if text[i] == "\\":
                        i += 2
                    elif text[i] == '"':
                        i += 1
                        closed = True
                        break
                    else:
                        i += 1
                if not closed:
                    raise ValueError("Unterminated Lean string")
                blank(start, min(i, n))
            else:
                i += 1
    return "".join(output)


DECLARATION = re.compile(
    r"^[ \t]*(?:@\[[^\n]*\][ \t]*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*"
    r"(?P<kind>def|abbrev|lemma|theorem|structure|class|inductive|opaque)[ \t]+"
    r"(?P<name>[^\s({:=]+)",
    re.MULTILINE,
)


def declarations(code: str) -> list[dict]:
    return [
        {
            "kind": match.group("kind"),
            "name": match.group("name"),
            "line": code.count("\n", 0, match.start()) + 1,
            "uses": [],
        }
        for match in DECLARATION.finditer(code)
    ]


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path, help="Root of the ProveIt git checkout")
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    repo = args.repo.resolve()
    out = args.out.resolve()
    head = git(repo, "rev-parse", "HEAD")
    if head != PIN:
        raise SystemExit(f"Expected pinned HEAD {PIN}; found {head}")
    if not (repo / TARGET).is_file():
        raise SystemExit(f"Missing target source: {TARGET}")
    out.mkdir(parents=True, exist_ok=True)

    source_paths = sorted(p for p in (repo / SRC).rglob("*.lean") if p.is_file())
    relative_paths = [p.relative_to(repo) for p in source_paths]
    expected_paths = {
        path for path in git(repo, "ls-tree", "-r", "--name-only", "HEAD", "--", SRC.as_posix()).splitlines()
        if path.endswith(".lean")
    }
    present_paths = {p.as_posix() for p in relative_paths}
    if expected_paths != present_paths:
        raise SystemExit(
            "Source inventory does not match pinned git tree: "
            f"{len(expected_paths - present_paths)} missing, "
            f"{len(present_paths - expected_paths)} extra Lean files"
        )

    source_records = []
    by_namespace: dict[str, dict[str, int]] = {}
    code_by_path: dict[Path, str] = {}
    text_by_path: dict[Path, list[str]] = {}
    for path in relative_paths:
        data = (repo / path).read_bytes()
        source_records.append(record(repo, path, text=True))
        source_relative = path.relative_to(SRC)
        namespace = source_relative.parts[0] if len(source_relative.parts) > 1 else "(root)"
        bucket = by_namespace.setdefault(namespace, {"lean_module_count": 0, "physical_lines": 0, "bytes": 0})
        bucket["lean_module_count"] += 1
        bucket["physical_lines"] += physical_lines(data)
        bucket["bytes"] += len(data)
        text = data.decode("utf-8")
        code_by_path[path] = mask_comments_and_strings(text)
        text_by_path[path] = text.splitlines()

    target_declarations = declarations(code_by_path[TARGET])
    shortnames: dict[str, dict] = {}
    for declaration in target_declarations:
        shortname = declaration["name"].rsplit(".", 1)[-1]
        if shortname in shortnames:
            raise ValueError(f"Ambiguous short declaration name: {shortname}")
        shortnames[shortname] = declaration
    name_pattern = re.compile(
        r"(?<![\w'])[.]?(?P<name>" + "|".join(re.escape(x) for x in sorted(shortnames, key=len, reverse=True))
        + r")(?![\w'])"
    )
    for path, code in code_by_path.items():
        if path == TARGET:
            continue
        for lineno, line in enumerate(code.splitlines(), 1):
            for name in sorted({m.group("name") for m in name_pattern.finditer(line)}):
                shortnames[name]["uses"].append({
                    "file": path.relative_to(SRC).as_posix(),
                    "line": lineno,
                    "text": text_by_path[path][lineno - 1].strip(),
                })
    symbol_audit = {
        "commit": PIN,
        "target": TARGET.as_posix(),
        "method": "Anchored declaration scan and code-only lexical uses; nested comments and strings masked. Not an elaborated dependency graph.",
        "declaration_count": len(target_declarations),
        "externally_referenced_name_count": sum(bool(d["uses"]) for d in target_declarations),
        "declarations": target_declarations,
    }
    write_json(out / "flag_density_symbol_uses.json", symbol_audit)

    proposals = []
    for folder in sorted(p for p in (repo / PROPOSALS).iterdir() if p.is_dir()):
        files = sorted(p for p in folder.rglob("*") if p.is_file())
        proposals.append({
            "name": folder.name,
            "path": folder.relative_to(repo).as_posix(),
            "file_count": len(files),
            "bytes": sum(p.stat().st_size for p in files),
            "extension_counts": dict(sorted(Counter(p.suffix or "(none)" for p in files).items())),
            "reviewable_text_file_count": sum(p.suffix in TEXT_SUFFIXES for p in files),
            "reviewable_text_bytes": sum(p.stat().st_size for p in files if p.suffix in TEXT_SUFFIXES),
            "files": [record(repo, p.relative_to(repo), text=p.suffix in TEXT_SUFFIXES) for p in files],
        })
    if len(proposals) != 13:
        raise ValueError(f"Pinned snapshot should contain 13 live proposal directories; found {len(proposals)}")

    with (repo / HISTORICAL).open(encoding="utf-8", newline="") as file:
        historical_rows = list(csv.DictReader(file, delimiter="\t"))
    if len(historical_rows) != 46:
        raise ValueError(f"Expected 46 historical exclusion rows; found {len(historical_rows)}")
    shutil.copyfile(repo / HISTORICAL, out / "historical_exclusions_source.tsv")
    historical = {
        "commit": PIN,
        "source": record(repo, HISTORICAL, text=True),
        "copied_as": "historical_exclusions_source.tsv",
        "row_count": len(historical_rows),
        "folder_names": [row["folder"] for row in historical_rows],
        "review_boundary": "This is a verbatim copy of a prior proposal's cumulative exclusion census. The present audit read the live reports and detailed historical inventories; it did not independently reread every retired proposal.",
        "additional_live_history_sources": [record(repo, p, text=True) for p in HISTORICAL_AUDITS],
    }
    write_json(out / "historical_exclusions_provenance.json", historical)

    snapshot = {
        "repository": "https://github.com/VladimirReshetnikov/ProveIt",
        "commit": PIN,
        "counting_scope": SRC.as_posix(),
        "counting_rule": "One .lean file under src is one source module. Physical lines are LF-delimited, including comments and blank lines; a final unterminated line counts once. Excludes dependencies, proposals, build outputs and Challenge.lean outside src.",
        "source_inventory_matches_git_tree": True,
        "lean_module_count": len(source_records),
        "physical_source_lines": sum(r["physical_lines"] for r in source_records),
        "source_bytes": sum(r["bytes"] for r in source_records),
        "by_namespace": dict(sorted(by_namespace.items())),
        "working_tree_changed_paths_in_grh": git(repo, "diff", "--name-only", "HEAD", "--", GRH.as_posix()).splitlines(),
        "target_declaration_count": len(target_declarations),
        "target_externally_referenced_name_count": symbol_audit["externally_referenced_name_count"],
        "key_files": {group: [record(repo, p, text=True) for p in paths] for group, paths in KEY_FILES.items()},
        "source_module_inventory": source_records,
        "live_proposal_directory_count": len(proposals),
        "live_proposal_file_count": sum(p["file_count"] for p in proposals),
        "live_proposal_reviewable_text_file_count": sum(p["reviewable_text_file_count"] for p in proposals),
        "live_proposal_reviewable_text_bytes": sum(p["reviewable_text_bytes"] for p in proposals),
        "live_proposals": proposals,
        "historical_exclusions": {"source": HISTORICAL.as_posix(), "row_count": len(historical_rows), "provenance_file": "historical_exclusions_provenance.json"},
        "verification_boundary": "Source inventory and lexical interface audit only. No Lean compilation or kernel verification is asserted.",
    }
    write_json(out / "source_snapshot.json", snapshot)
    print(json.dumps({
        "commit": PIN,
        "lean_module_count": snapshot["lean_module_count"],
        "physical_source_lines": snapshot["physical_source_lines"],
        "target_declaration_count": len(target_declarations),
        "target_external_names": [d["name"] for d in target_declarations if d["uses"]],
        "live_proposal_directories": len(proposals),
        "historical_exclusion_rows": len(historical_rows),
    }, indent=2))


if __name__ == "__main__":
    main()
