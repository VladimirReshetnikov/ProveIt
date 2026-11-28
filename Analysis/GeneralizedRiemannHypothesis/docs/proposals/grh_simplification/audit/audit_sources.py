#!/usr/bin/env python3
"""Reproduce the source pin, hashes, scoped line counts, and lexical consumers.

This is a source audit, not a Lean dependency extractor or a proof checker.
No repository file is modified. Python standard library only.
"""
import argparse
import csv
import hashlib
import io
import json
import re
import subprocess
from pathlib import Path

PIN = "5719b1e3620ac993a600a9fcd8ae28e6e6ace986"
FIRST_PIN = "065d677592940df3a48762d427d3efa6bd3acdef"
BASE = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/"
FILES = [
    "src/New/UpperBound/Seesaw/NeighbourLattice.lean",
    "src/New/UpperBound/Seesaw/AdmissibleEvaluation.lean",
    "src/New/UpperBound/Seesaw/EdgePairEvaluation.lean",
    "src/New/UpperBound/Seesaw/NeighbourVacuum.lean",
    "src/Lib/Weil/Construction/VacuumProjections.lean",
    "src/Lib/Weil/Construction/FiniteMultiplier.lean",
    "src/Lib/Weil/Construction/FiniteCocycle.lean",
    "src/Lib/DiscreteSeries/Character/MultiplicityOrbitalIntegral.lean",
    "src/Lib/DiscreteSeries/Character/FormalDegree.lean",
    "src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean",
    "src/New/Reduction/MainInequality.lean",
    "src/Main.lean", "src/Statements.lean", "README.md", "lean-toolchain",
    "lake-manifest.json",
]
NAMES = [
    "neighbourAxis", "neighbourScale", "neighbourMatrix", "neighbourCoeff",
    "neighbourUnitary", "scalingUnitary", "latticeUnitary", "neighbourLift",
    "planeCoeff", "isotropicCoeff", "latticeLift", "zeroTermLattice",
    "exists_sub_orthogonal_of_zeroTermFin_ne_zero", "exists_eq_smul_omega_vacElem",
    "omega_vacElem_sum", "IsWeylFamily", "virtualChar",
]


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def code_lines(text):
    """Strip nested Lean block comments and line comments, preserving strings.

    Counts nonblank lines containing source tokens. This is explicitly a lexical
    count; it does not measure elaborated declarations or proof complexity.
    """
    depth = 0
    string = False
    escape = False
    out = []
    for line in text.splitlines():
        kept = []
        i = 0
        while i < len(line):
            two = line[i:i+2]
            if depth:
                if two == "/-":
                    depth += 1
                    i += 2
                elif two == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif string:
                c = line[i]
                kept.append(c)
                if escape:
                    escape = False
                elif c == "\\":
                    escape = True
                elif c == '"':
                    string = False
                i += 1
            elif two == "--":
                break
            elif two == "/-":
                depth = 1
                i += 2
            else:
                c = line[i]
                kept.append(c)
                string = c == '"'
                i += 1
        out.append(bool("".join(kept).strip()))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("repository", type=Path)
    ap.add_argument("--out", type=Path, default=Path(__file__).with_name("source_manifest.json"))
    args = ap.parse_args()
    records = []
    texts = {}
    for name in FILES:
        path = BASE + name
        data = git(args.repository, "show", f"{PIN}:{path}")
        text = data.decode()
        texts[name] = text
        blob = git(args.repository, "rev-parse", f"{PIN}:{path}").decode().strip()
        original_blob = git(args.repository, "rev-parse", f"{FIRST_PIN}:{path}").decode().strip()
        records.append({
            "path": path, "blob": blob, "sha256": hashlib.sha256(data).hexdigest(),
            "bytes": len(data), "physical_lines": len(text.splitlines()),
            "nonblank_noncomment_lines": sum(code_lines(text)) if name.endswith(".lean") else None,
            "unchanged_since_first_pin": blob == original_blob,
            "url": f"https://github.com/VladimirReshetnikov/ProveIt/blob/{PIN}/{path}",
        })
    ranges_file = Path(__file__).with_name("replacement_regions.csv")
    counts = []
    if ranges_file.exists():
        for row in csv.DictReader(ranges_file.open()):
            name = row["file"]
            full = next(k for k in texts if k.endswith("/" + name))
            a, b = int(row["start"]), int(row["end"])
            flags = code_lines(texts[full])
            assert 1 <= a <= b <= len(flags)
            counts.append({**row, "start": a, "end": b,
                "physical_lines": b-a+1,
                "nonblank_noncomment_lines": sum(flags[a-1:b])})
    src_paths = git(args.repository, "ls-tree", "-r", "--name-only", PIN, BASE + "src").decode().splitlines()
    uses = {name: [] for name in NAMES}
    lean_count = 0
    for path in src_paths:
        if not path.endswith(".lean"):
            continue
        lean_count += 1
        text = git(args.repository, "show", f"{PIN}:{path}").decode()
        for name in NAMES:
            hits = [i for i, line in enumerate(text.splitlines(), 1) if name in line]
            if hits:
                uses[name].append({"path": path, "lines": hits})
    totals = {}
    for proposal in sorted({r["proposal"] for r in counts}):
        part = [r for r in counts if r["proposal"] == proposal]
        totals[proposal] = {
            "gross_physical_lines": sum(r["physical_lines"] for r in part),
            "gross_nonblank_noncomment_lines": sum(r["nonblank_noncomment_lines"] for r in part),
            "net_savings_measured": False,
        }
    result = {"repository": "VladimirReshetnikov/ProveIt", "source_pin": PIN,
        "first_analysis_pin": FIRST_PIN, "lean_file_count": lean_count,
        "method": "git blobs, physical and lexical noncomment counts; lexical name uses, not elaborated dependency analysis",
        "files": records, "replacement_regions": counts, "totals": totals,
        "lexical_consumers": uses}
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"pin": PIN, "lean_file_count": lean_count, "totals": totals}, indent=2))


if __name__ == "__main__":
    main()
