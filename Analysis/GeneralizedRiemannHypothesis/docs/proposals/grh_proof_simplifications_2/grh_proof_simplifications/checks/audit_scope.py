"""Reproduce the module paths, immediate call sites, and proposal census."""
import argparse
from collections import deque
from pathlib import Path
import re
import subprocess


REVISION = "42fef19fc350f962f2764d4f969997453437fe61"
BASE = Path("Analysis/GeneralizedRiemannHypothesis")
TARGET = "Lib.Shimura.Deformation.TangentCount"
CALLS = [
    ("Lib/Shimura/Deformation/TangentBound.lean", "finrank_le_of_placeTorsion"),
    ("Lib/Shimura/ThetaModuli/UniversalFamily.lean", "finrank_tangent_le_card_index_sub_one"),
    ("Lib/Shimura/ThetaModuli/UniversalFamily.lean", "exists_smooth_near_arc"),
    ("Lib/GaloisRep/Main/SeedRepresentation.lean", "ThetaNull.nonempty_universalFamily"),
]


def shortest_path(graph, target):
    queue = deque([("Main",)])
    visited = {"Main"}
    while queue:
        path = queue.popleft()
        if path[-1] == target:
            return path
        for neighbor in graph.get(path[-1], ()):
            if neighbor not in visited:
                visited.add(neighbor)
                queue.append((*path, neighbor))
    raise ValueError(f"No path from Main to {target}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="ProveIt git checkout")
    args = parser.parse_args()
    head = subprocess.check_output(["git", "-C", args.checkout, "rev-parse", "HEAD"],
                                   text=True).strip()
    if head != REVISION:
        print(f"Note: checkout {head} differs from study revision {REVISION}.")
    base = args.checkout / BASE
    src = base / "Lean/grh/src"
    modules = {".".join(p.relative_to(src).with_suffix("").parts):
               re.findall(r"^import\s+([\w.]+)", p.read_text(), re.MULTILINE)
               for p in src.rglob("*.lean")}
    print("Commit", head)
    print("One shortest import path")
    print(" -> ".join(shortest_path(modules, TARGET)))
    print("Direct use sites (ignoring line comments and declarations)")
    for file, term in CALLS:
        lines = (src / file).read_text().splitlines()
        for n, line in enumerate(lines, start=1):
            if not line.lstrip().startswith(("--", "/-", "`", "lemma", "theorem")) and term in line:
                print(f"  {file}:{n}  {line.strip()}")
    print("Proposal directories and matches for source-specific names")
    identifiers = ["finrank_le_of_placeTorsion", "finrank_tangent_le_card_index_sub_one",
                   "TangentCount", "transfer_firstEntry", "transfer_firstEntry_diagGL"]
    for directory in sorted((base / "docs/proposals").iterdir()):
        if not directory.is_dir():
            continue
        files = [p for p in directory.rglob("*") if p.is_file() and
                 p.suffix.lower() in {".tex", ".md", ".tsv"}]
        hits = {term for p in files for term in identifiers if term in p.read_text()}
        print(f"  {directory.name}: {len(files)} texts, "
              + (", ".join(sorted(hits)) if hits else "no matching identifier"))


if __name__ == "__main__":
    main()
