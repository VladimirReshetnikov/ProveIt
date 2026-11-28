#!/usr/bin/env python3
"""Read-only source anchors and reference census at the audited ProveIt commit."""
import argparse
import re
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("checkout", type=Path, help="ProveIt checkout at e091e5131af582af7dcc6f0ed4c9367f0569c6cc")
source = parser.parse_args().checkout / "Analysis/GeneralizedRiemannHypothesis/Lean/grh/src"
haar = source / "Lib/DiscreteSeries/Haar"
mass = haar / "TotalMass.lean"
anchors = {
    mass: {113: "def outerCoords", 116: "theorem continuous_outerCoords",
        122: "def HasGramDensity", 132: "theorem HasGramDensity.lintegral_conjTranspose_mulVec",
        189: "theorem HasGramDensity.succ", 241: "lemma apply_gramCoords_joinCol",
        263: "theorem exists_hasGramDensity", 297: "instance isProbabilityMeasure_haarU",
        325: "IsProbabilityMeasure"},
    haar / "CayleyChart.lean": {315: "def cayleyDenom", 356: "abbrev cayleyDensity",
        365: "def volU", 374: "def haarU", 389: "lemma det_cayleyDenom_one_ne_zero",
        497: "theorem lintegral_eq_cayleyChart"},
    haar / "GramCoordinates.lean": {433: "theorem exists_measurePreserving_hermCorner"},
    source / "Lib/DiscreteSeries/Bruhat/ComplexPlace.lean": {438: "instance : IsProbabilityMeasure"},
    source / "Lib/General/LinearAlgebra/HermitianMatrices.lean": {327: "def skewOfReal"},
}
for path, expected in anchors.items():
    lines = path.read_text().splitlines()
    for number, token in expected.items():
        assert token in lines[number - 1], (path, number, token)
print(f"Matched {sum(map(len, anchors.values()))} declaration anchors.")
all_paths = list(source.rglob("*.lean"))
names = r"\b(?:outerCoords|continuous_outerCoords|HasGramDensity|apply_gramCoords_joinCol|exists_hasGramDensity)\b"
refs = [p for p in all_paths if p != mass and re.search(names, p.read_text())]
assert not refs, refs
print(f"No external textual references to the seven auxiliary declarations in {len(all_paths)} source files.")
