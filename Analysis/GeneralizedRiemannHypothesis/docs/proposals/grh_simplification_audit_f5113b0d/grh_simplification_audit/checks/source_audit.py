#!/usr/bin/env python3
"""Read-only census of the pinned GRH source and its module import closure.

This is a source inspection, not a Lean kernel checker. It deliberately makes
no claim that absence of suspicious source tokens certifies a theorem.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

PIN = "f5113b0d7c580651d0850da55758e235e3ab696b"
PREFIX = Path("Analysis/GeneralizedRiemannHypothesis")


def code_only(s: str) -> str:
    """Blank nested Lean comments and strings, preserving line boundaries."""
    out = list(s)
    i = 0
    depth = 0
    quoted = False
    line = False
    while i < len(s):
        if line:
            if s[i] == "\n":
                line = False
            else:
                out[i] = " "
            i += 1
        elif depth:
            if s.startswith("/-", i):
                out[i:i+2] = "  "
                depth += 1
                i += 2
            elif s.startswith("-/", i):
                out[i:i+2] = "  "
                depth -= 1
                i += 2
            else:
                if s[i] != "\n":
                    out[i] = " "
                i += 1
        elif quoted:
            if s[i] == "\\" and i+1 < len(s):
                out[i:i+2] = "  "
                i += 2
            elif s[i] == '"':
                out[i] = " "
                quoted = False
                i += 1
            else:
                if s[i] != "\n":
                    out[i] = " "
                i += 1
        elif s.startswith("/-", i):
            out[i:i+2] = "  "
            depth = 1
            i += 2
        elif s.startswith("--", i):
            out[i:i+2] = "  "
            line = True
            i += 2
        elif s[i] == '"':
            out[i] = " "
            quoted = True
            i += 1
        else:
            i += 1
    return "".join(out)


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("repository", type=Path)
    p.add_argument("--output", type=Path)
    args = p.parse_args()
    repo = args.repository.resolve()
    actual = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=repo, text=True
    ).strip()
    if actual != PIN:
        raise SystemExit(f"Expected {PIN}, found {actual}; no pinned census written.")
    root = repo / PREFIX / "Lean/grh/src"
    sources = {
        ".".join(f.relative_to(root).with_suffix("").parts): f
        for f in root.rglob("*.lean")
    }
    imports, records = {}, []
    token_names = ["sorry", "admit", "axiom", "unsafe", "sorryAx",
                   "skipKernelTC", "implemented_by", "native_decide"]
    hazards = {name: [] for name in token_names}
    for mod, file in sorted(sources.items()):
        raw = file.read_text()
        code = code_only(raw)
        imports[mod] = re.findall(r"^\s*import\s+([\w.]+)", code, re.M)
        for name in token_names:
            for match in re.finditer(r"\b" + re.escape(name) + r"\b", code):
                hazards[name].append({
                    "path": str(file.relative_to(repo)),
                    "line": code[:match.start()].count("\n")+1,
                })
        records.append({
            "module": mod,
            "path": str(file.relative_to(repo)),
            "physical_lines": len(raw.splitlines()),
            "nonblank_code_lines": sum(bool(x.strip()) for x in code.splitlines()),
            "sha256": hashlib.sha256(file.read_bytes()).hexdigest(),
        })
    reachable = set()
    def visit(mod):
        if mod in reachable or mod not in sources:
            return
        reachable.add(mod)
        for dep in imports[mod]:
            visit(dep)
    visit("Main")
    proposals = repo / PREFIX / "docs/proposals"
    proposal_files = [f for f in proposals.rglob("*") if f.is_file()]
    result = {
        "repository": "https://github.com/VladimirReshetnikov/ProveIt",
        "commit": actual,
        "scope": "Dependency/interface audit, not full proof checking",
        "source_files": len(records),
        "physical_lines": sum(x["physical_lines"] for x in records),
        "nonblank_code_lines": sum(x["nonblank_code_lines"] for x in records),
        "reachable_files_from_Main": len(reachable),
        "reachable_physical_lines": sum(x["physical_lines"] for x in records
                                         if x["module"] in reachable),
        "unreachable": [x for x in records if x["module"] not in reachable],
        "source_token_scan": hazards,
        "source_token_scan_limit": "Absence of tokens is not kernel verification; comments and strings are blanked by a small lexical scanner.",
        "proposal_directories": sorted(f.name for f in proposals.iterdir() if f.is_dir()),
        "proposal_files": len(proposal_files),
        "proposal_extensions": dict(sorted(Counter(f.suffix for f in proposal_files).items())),
        "sources": records,
    }
    output = json.dumps(result, indent=2)+"\n"
    if args.output:
        args.output.write_text(output)
    print(json.dumps({k: v for k, v in result.items() if k != "sources"}, indent=2))


if __name__ == "__main__":
    main()
