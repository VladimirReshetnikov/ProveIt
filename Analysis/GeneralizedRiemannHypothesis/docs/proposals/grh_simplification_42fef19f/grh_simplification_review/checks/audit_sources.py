#!/usr/bin/env python3
"""Reproduce pinned-source fingerprints and gross-region counts.

Usage: python checks/audit_sources.py /path/to/ProveIt
Requires the three source directories named in the user's request.
This is a source audit, not a Lean elaboration/build check.
"""
import argparse, hashlib, json, subprocess
from pathlib import Path

PIN = "42fef19fc350f962f2764d4f969997453437fe61"
ROOT = "Analysis/GeneralizedRiemannHypothesis"
FILES = [
    "Lean/grh/lean-toolchain", "Lean/grh/README.md",
    "Lean/grh/src/Lib/SiegelWeil/NeighbourLattices.lean",
    "Lean/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean",
    "Lean/grh/src/Lib/SiegelWeil/UnramifiedSeries/RallisSeries.lean",
    "Lean/grh/src/Lib/SiegelWeil/RallisInner/SharpData.lean",
    "Lean/grh/src/Lib/SiegelWeil/Reproduction.lean",
    "Lean/grh/src/Lib/Weil/Construction/FiniteMultiplier.lean",
    "Lean/grh/src/New/Spanning/RemainingTerms/Discriminants.lean",
    "Lean/grh/src/New/OneLift/ComparisonOperator/ExchangeData.lean",
    "Lean/grh/src/New/OneLift/ComparisonOperator/ThreeExchanges.lean",
    "Lean/grh/src/New/OneLift/ComparisonOperator/ProductsSpan.lean",
    "Lean/grh/src/New/OneLift/ComparisonOperator/LineCoordinates.lean",
    "Lean/grh/src/New/OneLift/ComparisonOperator/FirstFactors.lean",
    "Lean/grh/src/New/OneLift/ComparisonOperator/GluingMaps.lean",
    "Lean/grh/src/New/OneLift/ComparisonOperator/GluedForms.lean",
    "Lean/grh/src/Lib/GaloisRep/Main/AllRanks.lean",
    "Lean/grh/src/Lib/GaloisRep/Main/ThetaLift.lean",
    "Lean/grh/src/New/Determinant/Exchange/ExplicitMatching.lean",
    "Lean/grh/src/New/Determinant/Norms/AdjointThetaLift.lean",
    "Lean/grh/src/New/Determinant/Chain/TriangleLifts.lean",
    "Lean/grh/src/New/Reduction/Data/AdmissibleData.lean",
    "Lean/grh/src/New/Reduction/Data/Magnitudes.lean",
    "Lean/grh/src/New/Reduction/MainInequality.lean",
    "Lean/grh/src/Lib/DiscreteSeries/Bessel/Basic.lean",
    "Lean/grh/src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean",
    "Lean/grh/src/Lib/DiscreteSeries/Haar/CayleyChart.lean",
    "Lean/grh/src/Lib/DiscreteSeries/Bruhat/BigCell.lean",
    "docs/guide/chapters/overview.tex", "docs/guide/chapters/comparison.tex",
]
parser = argparse.ArgumentParser()
parser.add_argument("repository", type=Path)
args = parser.parse_args()
head = subprocess.check_output(["git","-C",str(args.repository),"rev-parse","HEAD"], text=True).strip()
if head != PIN:
    raise SystemExit(f"Expected {PIN}, found {head}; use the pinned snapshot.")
records = []
for file in FILES:
    p = args.repository/ROOT/file
    if not p.is_file():
        records.append({"path": ROOT+"/"+file, "missing":True})
        continue
    data=p.read_bytes()
    records.append({"path":ROOT+"/"+file,"sha256":hashlib.sha256(data).hexdigest(),
                    "bytes":len(data),"physical_lines":len(data.splitlines()),
                    "url":f"https://github.com/VladimirReshetnikov/ProveIt/blob/{PIN}/{ROOT}/{file}"})
regions = [
    {"file":"Lean/grh/src/Lib/SiegelWeil/NeighbourLattices.lean", "first":1, "last":696,
     "kind":"conditional removal", "note":"Only after all Rallis consumers migrate."},
    {"file":"Lean/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean",
     "first":211,"last":280,"kind":"conditional removal",
     "note":"Walk majorant, including comments. No external declaration consumer found."},
    {"file":"Lean/grh/src/Lib/SiegelWeil/UnramifiedSeries/VacuumCoefficients.lean",
     "first":407,"last":662,"kind":"conditional replacement",
     "note":"Neighbour steps and coefficient estimate. New zeta adapters must be subtracted."},
    {"file":"Lean/grh/src/Lib/DiscreteSeries/Bessel/UnipotentHaarMeasure.lean",
     "first":195,"last":614,"kind":"Cayley comparison region",
     "note":"420 gross lines; shared linear normalization and regrouping may be retained."},
]
for item in regions:
    item["physical_lines"] = item["last"]-item["first"]+1
    lines=(args.repository/ROOT/item["file"]).read_bytes().splitlines(keepends=True)
    item["region_sha256"]=hashlib.sha256(b"".join(lines[item["first"]-1:item["last"]])).hexdigest()
result={"commit":head,"files":records,"regions":regions,
        "Rallis_gross_physical_lines":sum(item["physical_lines"] for item in regions[:3]),
        "net_savings":"Not measured. No replacement has been compiled."}
out=Path(__file__).resolve().parent.parent/"audit"/"source_manifest.json"
out.write_text(json.dumps(result,indent=2)+"\n")
print(f"Pinned {head}; {len(records)} file records; Rallis gross region 1022 lines. Net unmeasured.")
