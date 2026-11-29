"""Audit the project-local imports at either documented ProveIt revision."""
import argparse
from collections import deque
import hashlib
import json
from pathlib import Path
import re

BASE = "42fef19fc350f962f2764d4f969997453437fe61"
FRESH = "6a67b12661e9ba9f9310381ded321e74752462f4"
REGION = "Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion"
GROWTH = "Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth"
PRIMES = "Lib.Analytic.Primes"
ARITHMETIC = "New.Reduction.Data.Existence"
PNT = "New.Reduction.Zeros.PrimeNumberTheorem"
ONE_SIDED = "New.Reduction.OneSidedBound"

def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def paths_from_main(edges):
    paths = {"Main": ["Main"]}
    queue = deque(["Main"])
    while queue:
        module = queue.popleft()
        for child in edges[module]:
            if child not in paths:
                paths[child] = paths[module] + [child]
                queue.append(child)
    return paths

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("subdirectory", type=Path, help="Analysis/GeneralizedRiemannHypothesis")
    parser.add_argument("--revision", choices=[BASE, FRESH], default=BASE)
    args = parser.parse_args()
    root = args.subdirectory.resolve()
    src = root / "Lean/grh/src"
    files = {".".join(p.relative_to(src).with_suffix("").parts): p
             for p in sorted(src.rglob("*.lean"))}
    edges = {m: [n for n in re.findall(r"^import\s+([.\w]+)", p.read_text(), re.M) if n in files]
             for m, p in files.items()}
    rhs = paths_from_main(edges)
    def simulate(remove, add=()):
        altered = {m: [n for n in imports if (m, n) not in remove] for m, imports in edges.items()}
        for m, n in add:
            altered[m].append(n)
        new = paths_from_main(altered)
        return {"reachable": len(new), "removed_from_Main": sorted(rhs.keys() - new.keys())}
    targets = [GROWTH, REGION, PRIMES, ARITHMETIC, PNT, ONE_SIDED, "New.Spanning.MainTerm.BadTypes", "Main"]
    cut = {(PRIMES, REGION)}
    print(json.dumps({
        "revision_label": args.revision,
        "note": "Validate the checkout commit independently. This is static import reachability, not a build.",
        "local_modules": len(files),
        "reachable_from_Main": len(rhs),
        "shortest_paths_to_targets": {m: rhs.get(m) for m in targets},
        "direct_importers": {n: sorted(m for m, ns in edges.items() if n in ns) for n in targets[:5]},
        "source_blobs": {m: git_blob(files[m]) for m in targets},
        "physical_lines": {m: len(files[m].read_text().splitlines()) for m in targets},
        "gross_sections": {"Primes_disk": [133,172], "Primes_Newman_and_consumer": [231,453]},
        "cut_Primes_to_ZeroFreeRegion": simulate(cut),
        "cut_Primes_to_ZeroFreeRegion_use_Growth_directly": simulate(cut, [(PRIMES, GROWTH)]),
        "also_cut_OneSidedBound_to_old_PNT": simulate(cut | {(ONE_SIDED, PNT)}),
        "proposal_folders": sorted(p.name for p in (root/"docs/proposals").iterdir() if p.is_dir()),
    }, indent=2, ensure_ascii=False))

if __name__ == "__main__":
    main()
