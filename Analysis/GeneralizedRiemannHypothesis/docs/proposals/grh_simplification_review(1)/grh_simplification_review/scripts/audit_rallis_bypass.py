#!/usr/bin/env python3
"""Reproduce source sizes and lexical dependency audit for the Rallis bypass.

Usage: python audit_rallis_bypass.py READABLE_REPO COMPACT_REPO OUTPUT_DIR
This is a source audit, not Lean elaboration or a compilation test.
"""
from __future__ import annotations

import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

READABLE_COMMIT = "cb598e155abe988e665222b7865f30f2c10bebef"
COMPACT_COMMIT = "72fead102f663d5c7a407964a13dc0cf9d977207"
READABLE_PREFIX = Path("Analysis/GeneralizedRiemannHypothesis/Lean/grh/src")
COMPACT_PREFIX = Path("grh-compact/src")

MODULES = {
    "Lib/SiegelWeil/NeighbourLattices.lean": [(1, 696)],
    "Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean": [(211, 280), (377, 405), (407, 662)],
    "Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean": [(75, 126), (130, 140), (394, 461), (474, 503)],
}
WRAPPERS = [
    ("New/Determinant/Norms/AdjointThetaLift.lean", 734, 739, "liftSeries"),
    ("New/Determinant/Norms/AdjointThetaLift.lean", 745, 832, "universal principal-form Rallis endomorphism"),
    ("New/Determinant/Norms/AdjointThetaLift.lean", 1002, 1013, "adjoint identity through universal Rallis operator"),
    ("New/Spanning/Multiplicities/EqualMultiplicities.lean", 281, 331, "universal good-form Rallis wrappers"),
]
READABLE_FILES = list(MODULES) + [
    "Lib/SiegelWeil/RallisInner/Doubling.lean",
    "Lib/SiegelWeil/RallisInner/SharpData.lean",
    "New/Determinant/Norms/AdjointThetaLift.lean",
    "New/Spanning/Multiplicities/EqualMultiplicities.lean",
    "New/Determinant/Chain/NormOfChain.lean",
    "New/OneLift/HeckeValues/CharacterLiftNorm.lean",
    "New/Determinant/Chain/TriangleLifts.lean",
]
COMPACT_FILES = [
    "Lib/SiegelWeil/RallisInner/SharpData.lean",
    "Lib/Weil/CompactLift/RallisFormula.lean",
    "New/Trace/GoodFormTransfer.lean",
    "New/Rows/RowVolume.lean",
    "New/Exchange/CharacterLiftNorm.lean",
    "New/Exchange/TriangleArrows.lean",
]
COLLISIONS = {
    "IsNeighbourVector": "Different type New.UpperBound...IsNeighbourVector, declared in New/UpperBound/Seesaw/NeighbourLattice.lean111; not New.SiegelWeil.IsNeighbourVector",
    "of_smul": "DirectSum.of_smul in Hodge/CupProduct, not MapsNeighbour.of_smul",
    "line": "Generic field name; no external use of the namespaced neighbour declaration identified",
    "smul": "Generic method name; no external use of IsNeighbourVector.smul identified",
    "mono": "Generic method name; no remaining external IsUnramifiedOn.mono consumer identified",
}


def uncomment(text: str) -> str:
    """Replace nested Lean comments by spaces, preserving line numbers."""
    out = list(text)
    i, depth, string = 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                out[i:i + 2] = "  "
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                out[i:i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif string:
            if text[i] == "\\":
                i += 2
            else:
                if text[i] == '"':
                    string = False
                i += 1
        elif text[i] == '"':
            string = True
            i += 1
        elif text.startswith("/-", i):
            out[i:i + 2] = "  "
            depth = 1
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end == -1:
                end = len(text)
            out[i:end] = " " * (end - i)
            i = end
        else:
            i += 1
    return "".join(out)


def intervals(points: set[int]) -> list[tuple[int, int]]:
    result = []
    for i in sorted(points):
        if result and i == result[-1][1] + 1:
            result[-1] = (result[-1][0], i)
        else:
            result.append((i, i))
    return result


def write_tsv(path: Path, header: list[str], rows: list[list]) -> None:
    with path.open("w", newline="") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def main() -> None:
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    readable, compact, output = map(Path, sys.argv[1:])
    output.mkdir(parents=True, exist_ok=True)
    for repo, expected in [(readable, READABLE_COMMIT), (compact, COMPACT_COMMIT)]:
        actual = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
        if actual != expected:
            raise SystemExit(f"Wrong revision in {repo}: {actual}, expected {expected}")

    manifest = {"readable_commit": READABLE_COMMIT, "compact_commit": COMPACT_COMMIT, "files": []}
    region_rows, size_rows = [], []
    gross = prior_total = residual_total = 0
    for name, prior in MODULES.items():
        content = (readable / READABLE_PREFIX / name).read_text()
        lines = content.splitlines()
        code = uncomment(content).splitlines()
        prior_lines = {i for lo, hi in prior for i in range(lo, hi + 1)}
        residual = set(range(1, len(lines) + 1)) - prior_lines
        size_rows.append([name, len(lines), sum(bool(s.strip()) for s in code), len(prior_lines), len(residual)])
        gross += len(lines)
        prior_total += len(prior_lines)
        residual_total += len(residual)
        for label, ranges in [("previously targeted union", prior), ("outside previous region union", intervals(residual))]:
            for lo, hi in ranges:
                raw = "\n".join(lines[lo - 1:hi]) + "\n"
                region_rows.append([name, lo, hi, hi - lo + 1, sum(bool(s.strip()) for s in code[lo - 1:hi]), label, hashlib.sha256(raw.encode()).hexdigest()])
    wrapper_total = 0
    for name, lo, hi, label in WRAPPERS:
        content = (readable / READABLE_PREFIX / name).read_text()
        raw = "\n".join(content.splitlines()[lo - 1:hi]) + "\n"
        code = uncomment(content).splitlines()
        wrapper_total += hi - lo + 1
        region_rows.append([name, lo, hi, hi - lo + 1, sum(bool(s.strip()) for s in code[lo - 1:hi]), "wrapper candidate: " + label, hashlib.sha256(raw.encode()).hexdigest()])
    assert (gross, prior_total, residual_total, wrapper_total) == (2030, 1212, 818, 157)
    manifest["budget"] = {"gross_three_modules": gross, "prior_target_union": prior_total,
        "outside_prior_target_union": residual_total, "wrapper_candidate_regions": wrapper_total,
        "net_savings": "Not measured. New code, retained helpers, and caller migration must be subtracted after a completed port."}

    for edition, repo, prefix, names, owner, commit in [
        ("readable", readable, READABLE_PREFIX, READABLE_FILES, "VladimirReshetnikov/ProveIt", READABLE_COMMIT),
        ("compact", compact, COMPACT_PREFIX, COMPACT_FILES, "lsernau/grh-lean", COMPACT_COMMIT),
    ]:
        for name in names:
            raw = (repo / prefix / name).read_bytes()
            manifest["files"].append({"edition": edition, "path": str(prefix / name),
                "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw),
                "physical_lines": len(raw.splitlines()),
                "url": f"https://github.com/{owner}/blob/{commit}/{prefix / name}"})

    # Whole source tree is loaded once. Names are lexical, not elaborated dependencies.
    readable_root = readable / READABLE_PREFIX
    cache = {str(p.relative_to(readable_root)): uncomment(p.read_text()) for p in readable_root.rglob("*.lean")}
    decl_rx = re.compile(r"(?m)^\s*(?:noncomputable\s+)?(?:def|abbrev|lemma|theorem|structure|class)\s+([^\s({:\[]+)")
    hits = []
    generic_collisions = []
    for module in MODULES:
        for match in decl_rx.finditer(cache[module]):
            full = match.group(1)
            short = full.rsplit(".", 1)[-1]
            if short in ("line", "smul", "mono"):
                generic_collisions.append([module, full, COLLISIONS[short]])
                continue
            rx = re.compile(r"(?<!\w)" + re.escape(short) + r"(?!\w)")
            for caller, text in cache.items():
                if caller in MODULES:
                    continue
                for i, line in enumerate(text.splitlines(), 1):
                    if rx.search(line):
                        classification = COLLISIONS.get(short, "consumer: retain small interface or migrate one of four client families")
                        if short == "cosetRep" and caller.endswith("FalseLifts/HyperbolicPlaneStep.lean"):
                            classification = "Different local let-binding cosetRep, not SiegelWeil.cosetRep"
                        hits.append([module, full, caller, i, classification, line.strip()])
    imports = []
    module_names = {name.removesuffix(".lean").replace("/", ".") for name in MODULES}
    for caller, text in cache.items():
        for i, line in enumerate(text.splitlines(), 1):
            if line.startswith("import "):
                target = line.split()[1]
                if target in module_names:
                    imports.append([caller, i, target])
    compact_occurrences = []
    for p in (compact / COMPACT_PREFIX).rglob("*.lean"):
        code = uncomment(p.read_text())
        if re.search(r"\b(?:rallisSeries|rallisOperator|rallisOnGood)\b", code):
            compact_occurrences.append(str(p.relative_to(compact / COMPACT_PREFIX)))
    assert not compact_occurrences
    manifest["audit_limit"] = "Lexical, comment-stripped source search with explicit namespace-collision review; not an elaborated Lean dependency graph. The three candidate modules contain no instances or simp attributes. A full build is the final check."
    manifest["compact_function_series_occurrences"] = compact_occurrences
    write_tsv(output / "rallis_module_budget.tsv", ["module", "physical_lines", "nonblank_code_lines", "prior_target_union", "outside_prior_target_union"], size_rows)
    write_tsv(output / "rallis_regions.tsv", ["module", "first", "last", "physical_lines", "nonblank_code_lines", "scope", "region_sha256"], region_rows)
    write_tsv(output / "rallis_external_consumers.tsv", ["defining_module", "declaration", "consumer", "line", "classification", "code"], hits)
    write_tsv(output / "rallis_name_collisions.tsv", ["defining_module", "declaration", "review"], generic_collisions)
    write_tsv(output / "rallis_direct_imports.tsv", ["consumer", "line", "import"], imports)
    (output / "rallis_source_manifest.json").write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps(manifest["budget"], indent=2))
    print(f"External lexical occurrences: {len(hits)}; direct imports: {len(imports)}")


if __name__ == "__main__":
    main()
