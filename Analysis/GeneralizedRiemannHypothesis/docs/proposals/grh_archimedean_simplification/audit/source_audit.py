#!/usr/bin/env python3
"""Reproduce the source and proposal inventory at the pinned ProveIt commit.

Usage: python3 source_audit.py /path/to/ProveIt [output.json]
No network access or repository modifications. Declaration-use searches are
lexical (comments and strings removed), not elaborated Lean dependency proofs.
"""
from __future__ import annotations
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

PIN = "6e1b236f34f7840c014fac93343746acfa69223b"
BASE = Path("Analysis/GeneralizedRiemannHypothesis")
REGIONS = [
    ("projector", "New/Spanning/Frames/RealPlaceGauge.lean", 599, 758),
    ("projection_disc", "New/Spanning/Frames/RealPlaceGauge.lean", 807, 846),
    ("unused_basis_wrapper", "New/Spanning/Frames/RealPlaceGauge.lean", 951, 985),
    ("common_bound_wrapper", "New/Spanning/Frames/RealPlaceGauge.lean", 993, 1050),
    ("dual_column_haar", "New/Spanning/Frames/RealPlaceGauge.lean", 78, 266),
    ("exact_depth_layer", "New/Spanning/Frames/RealPlaceGauge.lean", 1186, 1329),
    ("shell_depth_consumers", "New/Spanning/Frames/RealShells.lean", 311, 369),
]
NAMES = [
    "exists_unitary_mul_submatrix_eq_zero", "measurePreserving_normSq_prod_compl",
    "norm_unitary_conjTranspose_mulVec_le", "setLIntegral_inv_pow_sphereDensity_le",
    "exists_orthonormal_ker_lintegral_le", "closedBall_subset_image_commonVectors",
    "exists_orthonormal_mul_eq_zero_and_fixed", "exists_isCommonBound",
    "dualColumnGaussian", "dualColumnGaussian_succ_mul_heisenbergElem",
    "lintegral_dualColumnGaussian_ascConv", "dualColumnGaussian_inv",
    "lintegral_dualColumnGaussian_inv_besselHaar",
    "ascConv_heisenbergMeasure_eq_besselHaar", "lengthAt", "inducedLength",
    "realDepth", "realDepth_lt_iff", "exists_sq_le_realDepth",
    "stableProducts_eq", "depth_eq", "hasDeepVector_of_notMem",
]

def strip_lean(text: str) -> str:
    """Preserve newlines while removing nested block/line comments and strings."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        pair = text[i:i+2]
        c = text[i]
        if depth:
            if pair == "/-": depth += 1; out.extend("  "); i += 2; continue
            if pair == "-/": depth -= 1; out.extend("  "); i += 2; continue
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if string:
            if c == "\\" and i+1 < len(text):
                out.extend("  "); i += 2; continue
            if c == '"': string = False
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if pair == "/-": depth = 1; out.extend("  "); i += 2; continue
        if pair == "--":
            end = text.find("\n", i)
            if end < 0: end = len(text)
            out.extend(" " * (end-i)); i = end; continue
        if c == '"': string = True; out.append(" "); i += 1; continue
        out.append(c); i += 1
    return "".join(out)

def record(path: Path, root: Path) -> dict:
    data = path.read_bytes()
    return {"path": str(path.relative_to(root)), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def main() -> None:
    root = Path(sys.argv[1]).resolve()
    commit = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if commit != PIN:
        raise SystemExit(f"Expected {PIN}; found {commit}. Audit intentionally refuses another snapshot.")
    src = root / BASE / "Lean/grh/src"
    sources = sorted(src.rglob("*.lean"))
    texts = {str(p.relative_to(src)): p.read_text() for p in sources}
    stripped = {p: strip_lean(t).splitlines() for p,t in texts.items()}
    regions = []
    for name, path, lo, hi in REGIONS:
        lines = texts[path].splitlines()[lo-1:hi]
        code = stripped[path][lo-1:hi]
        regions.append({"name": name, "path": path, "first_line": lo, "last_line": hi,
                        "physical_lines": len(lines), "nonblank_code_lines": sum(bool(x.strip()) for x in code)})
    uses = {}
    for name in NAMES:
        pat = re.compile(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])")
        uses[name] = [{"path":p,"line":i,"code":s.strip()}
                      for p, lines in stripped.items() for i,s in enumerate(lines,1) if pat.search(s)]
    proposals = root / BASE / "docs/proposals"
    files = sorted(p for p in proposals.rglob("*") if p.suffix in {".tex", ".md", ".txt"})
    inventory = []
    for directory in sorted(p for p in proposals.iterdir() if p.is_dir()):
        selected = [p for p in files if directory in p.parents]
        inventory.append({"directory": directory.name, "files": [record(p, proposals) for p in selected]})
    selected_sources = sorted({src/r[1] for r in REGIONS} | {
        src/p for p in ["Main.lean", "Statements.lean", "New/Reduction/MainInequality.lean",
          "New/Spanning/Frames/Levels.lean", "New/Spanning/Frames/Depth.lean",
          "Lib/General/Analysis/GaussianIntegral.lean",
          "Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean",
          "New/Spanning/Unfolding/FillingAdmissible.lean",
          "New/UpperBound/Size/ArchimedeanSize.lean",
          "New/Reduction/Data/AdmissibleData.lean", "New/Reduction/Data/LevelAndTwists.lean"]})
    result = {"commit": commit, "lean_source_files":len(sources),
        "lean_physical_lines": sum(len(t.splitlines()) for t in texts.values()),
        "proposal_directories":len(inventory), "proposal_text_files":len(files),
        "proposal_extensions":{s:sum(p.suffix==s for p in files) for s in [".tex", ".md", ".txt"]},
        "replacement_surface":regions,
        "gross_physical_surface":sum(r["physical_lines"] for r in regions),
        "gross_code_surface":sum(r["nonblank_code_lines"] for r in regions),
        "interpretation":"Gross existing surface, not net savings. Public wrappers require replacement. One unused wrapper is separately identified.",
        "lexical_uses":uses, "source_manifest":[record(p, root) for p in selected_sources],
        "proposal_manifest":inventory}
    output = json.dumps(result, indent=2, ensure_ascii=False)+"\n"
    if len(sys.argv)>2: Path(sys.argv[2]).write_text(output)
    else: print(output)
    print(json.dumps({k:result[k] for k in ["commit","lean_source_files","lean_physical_lines",
        "proposal_directories","proposal_text_files","gross_physical_surface","gross_code_surface"]}), file=sys.stderr)

if __name__ == "__main__": main()
