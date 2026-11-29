#!/usr/bin/env python3
"""Read-only source census for the pinned GRH checkout.

Usage: python3 checks/check_sources.py /path/to/ProveIt
Prints JSON. Does not fetch, edit, compile, or infer elaborated dependencies.
"""

from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

PIN = "42fef19fc350f962f2764d4f969997453437fe61"
PREFIX = Path("Analysis/GeneralizedRiemannHypothesis/Lean/grh")
FILES = [
    "src/Main.lean", "src/Statements.lean", "GUIDE.md", "lean-toolchain",
    "lake-manifest.json", "src/New/Reduction/MainInequality.lean",
    "src/New/Spanning/Frames/Shells.lean",
    "src/New/Spanning/Frames/FiniteShells.lean",
    "src/New/Spanning/Frames/RealShells.lean",
    "src/New/Spanning/Frames/FiniteDepth.lean",
    "src/New/Spanning/Frames/Gains.lean",
    "src/New/Spanning/Frames/OneFrame.lean",
    "src/New/Spanning/Frames/StandardLevel.lean",
    "src/New/Spanning/MainTerm/FiniteSieveSystem.lean",
    "src/Lib/SiegelWeil/Mass.lean", "src/Lib/Cyclotomic/OddSha.lean",
    "src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean",
    "src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean",
]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    repo = Path(sys.argv[1]).resolve()
    head = subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
    ).strip()
    if head != PIN:
        raise SystemExit(f"Wrong revision: expected {PIN}; found {head}")
    clean = subprocess.run(
        ["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--", str(PREFIX)]
    )
    if clean.returncode != 0:
        raise SystemExit("Tracked GRH files differ from the pinned revision.")
    root = repo / PREFIX
    tracked = subprocess.check_output(
        ["git", "-C", str(repo), "ls-files", "--", str(PREFIX / "src")], text=True
    ).splitlines()
    sources = [repo / p for p in tracked if p.endswith(".lean")]
    if not sources or any(not p.is_file() for p in sources):
        raise SystemExit("The complete tracked GRH src tree must be materialized.")
    selected = []
    for rel in FILES:
        data = (root / rel).read_bytes()
        selected.append({
            "path": str(PREFIX / rel),
            "sha256": hashlib.sha256(data).hexdigest(),
            "bytes": len(data),
            "physical_lines": len(data.splitlines()),
        })
    hits = []
    pattern = re.compile(r"\.IsShell\b|^import New\.Spanning\.Frames\.Shells\b|\.lintegral_le_of_shells\b")
    for p in sources:
        for number, line in enumerate(p.read_text().splitlines(), 1):
            if pattern.search(line):
                hits.append({"path": str(p.relative_to(repo)), "line": number, "text": line.strip()})
    proposals = repo / "Analysis/GeneralizedRiemannHypothesis/docs/proposals"
    packages = sorted(p.name for p in proposals.iterdir() if p.is_dir())
    result = {
        "repository": "VladimirReshetnikov/ProveIt",
        "revision": head,
        "lean_source_files": len(sources),
        "physical_lean_source_lines": sum(len(p.read_bytes().splitlines()) for p in sources),
        "current_proposal_packages": packages,
        "selected_sources": selected,
        "textual_caller_and_import_hits": hits,
        "gross_superseded_regions": [
            {"path": "src/New/Spanning/Frames/Shells.lean", "first": 50, "last": 279, "lines": 230},
            {"path": "src/New/Spanning/Frames/FiniteShells.lean", "first": 185, "last": 262, "lines": 78},
        ],
        "gross_superseded_lines": 308,
        "net_savings_measured": False,
        "qualification": "Textual source facts only; no Lean elaboration or declaration-dependency extraction.",
    }
    assert len(sources) == 805
    assert result["physical_lean_source_lines"] == 471157
    assert len(packages) == 12
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
