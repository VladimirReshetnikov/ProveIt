#!/usr/bin/env python3
"""Record the precise source snapshot used by the accompanying mathematical review.

Usage: python3 checks/audit_sources.py /path/to/ProveIt > audit/source_manifest.json
No network, compilation, or modification of the checkout is performed.
Line counts include comments. This script is not a Lean proof checker.
"""
from pathlib import Path
from collections import Counter
import hashlib
import json
import re
import subprocess
import sys

PIN = "2e2be247561b157e0c6fe9d2ac061a444865c54b"
PREFIX = Path("Analysis/GeneralizedRiemannHypothesis")
DECLARATIONS = {
    "Lean/grh/src/Statements.lean": ["DirichletLNonvanishingRightOfHalf", "DirichletLZerosOnLine"],
    "Lean/grh/src/Main.lean": ["riemannHypothesis", "LFunction_ne_zero_of_half_lt_re"],
    "Lean/grh/src/New/Reduction/MainInequality.lean": ["star_inequality"],
    "Lean/grh/src/Lib/LocalGL/Iwahori/ParahoricStructure.lean": ["torusChar", "iwahoriHeckeHom", "IsIwahoriEigen"],
    "Lean/grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean": ["quadratic_relation", "exists_iwahoriHeckeHom_injective"],
    "Lean/grh/src/Lib/LocalGL/Iwahori/SphericalExponents.lean": [
        "sum_by_last_nonzero_coord", "exists_compactMean_and_swap_eq_sum",
        "parahoricEigenspace_mem_invtSubmodule",
        "New.IsExponent.eq_zero_of_apply_permGL_swap_eq_zero",
        "New.IsExponent.eq_zero_of_eq_zero_on_spherical"],
    "Lean/grh/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean": [
        "IsExponent.apply_partialHecke", "partialHecke_dual"],
    "Lean/grh/src/Lib/LocalGL/Iwahori/SortedExponents.lean": [
        "IsExponent.exists_sorted", "IsIwahoriEigen.exists_isExponent", "New.exists_sorted_of_detChar"],
    "Lean/grh/src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean": [
        "IsIwahoriEigen.exists_hasHeckePolyAt"],
    "Lean/grh/src/New/OneLift/ComparisonOperator/GluedLattices.lean": [
        "DividedLattice.exists_reducedInverse_eq", "exists_congruenceGroup_inv_eq_one_sub",
        "exists_divisor_assoc_stackOverGenScalar",
        "exists_genResidue_mul_stackOverGenScalar_eq_zero", "exists_isGlued"],
}


def main():
    repo = Path(sys.argv[1]).resolve()
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    if actual != PIN:
        raise SystemExit(f"Wrong snapshot: expected {PIN}, found {actual}")
    root = repo / PREFIX
    files = []
    for folder in ("Lean/grh/src", "docs/guide", "docs/proposals"):
        for path in sorted((root / folder).rglob("*")):
            if not path.is_file():
                continue
            if folder.endswith("src") and path.suffix != ".lean":
                continue
            if not folder.endswith("src") and path.suffix.lower() not in (".tex", ".md", ".txt"):
                continue
            data = path.read_bytes()
            rel = path.relative_to(root).as_posix()
            lines = data.decode("utf-8").splitlines()
            files.append({"path": rel, "bytes": len(data), "physical_lines": len(lines),
                          "nonblank_lines": sum(bool(x.strip()) for x in lines),
                          "sha256": hashlib.sha256(data).hexdigest(),
                          "url": f"https://github.com/VladimirReshetnikov/ProveIt/blob/{PIN}/{PREFIX.as_posix()}/{rel}"})
    lean = [f for f in files if f["path"].startswith("Lean/grh/src/")]
    declarations = []
    for rel, names in DECLARATIONS.items():
        lines = (root / rel).read_text().splitlines()
        for name in names:
            pattern = re.compile(r"\b(?:lemma|theorem|def|structure)\s+" + re.escape(name) + r"(?=\s|:|\(|$)")
            candidates = [(i, s) for i, s in enumerate(lines, 1) if pattern.search(s)]
            if len(candidates) != 1:
                raise AssertionError((rel, name, candidates))
            line, text = candidates[0]
            declarations.append({"path": rel, "declaration": name, "line": line,
                                 "text": text.strip(),
                                 "url": f"https://github.com/VladimirReshetnikov/ProveIt/blob/{PIN}/{PREFIX.as_posix()}/{rel}#L{line}"})
    categories = Counter(f["path"].split("/")[3] for f in lean)
    proposals = sorted(p.name for p in (root / "docs/proposals").iterdir() if p.is_dir())
    report = {"repository": "VladimirReshetnikov/ProveIt", "commit": actual,
              "lean_file_count": len(lean), "lean_physical_lines": sum(f["physical_lines"] for f in lean),
              "lean_nonblank_lines_including_comments": sum(f["nonblank_lines"] for f in lean),
              "lean_bytes": sum(f["bytes"] for f in lean), "lean_groups": dict(categories),
              "proposal_bundle_count": len(proposals), "proposal_bundles": proposals,
              "declarations": declarations, "files": files,
              "verification_scope": "Source identity and declaration locations only; no Lean build or kernel replay."}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
