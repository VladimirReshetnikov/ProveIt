#!/usr/bin/env python3
"""Reproduce the report's proposal comparison from Git objects.

Usage: python exclusion_audit.py /path/to/ProveIt
The checkout may point to any branch. All four commits listed below must
be available. A full clone suffices. A partial clone can fetch missing blobs.
Keep exclusion_audit.py and proposal_comparison_all.tsv in the same directory.
"""
import csv
import re
import subprocess
import sys
from pathlib import Path

REVISIONS = (
    ("initial", "90cbcfd64f275b6e53d7bbf773391cbf0b127809"),
    ("intermediate", "cf0334fc56ad10e11e6f80603be238f265f7632b"),
    ("final", "ef75c1ba72e4486879c1d2647c1de059836fdd90"),
    ("followup", "e091e5131af582af7dcc6f0ed4c9367f0569c6cc"),
)
BASE = "Analysis/GeneralizedRiemannHypothesis"
PROPOSALS = BASE + "/docs/proposals"
SRC = BASE + "/Lean/grh/src"
PATTERN = re.compile(r"Witt (extension|basis|completion)|Bessel[- ]length|"
                     r"hyperbolic (partners|completion)|dual vectors for the stationary|"
                     r"besselLength_le_of_dual|inverse.{0,9}Hankel", re.I)
TARGETS = (
    "New/Appendix/DiscreteSeries/StationaryPosition.lean",
    "New/Appendix/DiscreteSeries/PositionGroup.lean",
    "New/Appendix/DiscreteSeries/Positions.lean",
    "New/Spanning/Bessel/GramSection.lean",
    "New/Spanning/Bessel/Basic.lean",
    "New/Spanning/Bessel/LargeFunction.lean",
)
repo = Path(sys.argv[1]).resolve()


def git(*args):
    return subprocess.check_output(["git","-C",str(repo),*args],text=True).rstrip()


def sha_at(rev, path):
    return git("rev-parse",f"{rev}:{path}")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


with Path(__file__).with_name("proposal_comparison_all.tsv").open() as f:
    inventory = list(csv.DictReader(f,delimiter="\t"))

blobs = {}
for label, rev in REVISIONS:
    obj = rev+":"+PROPOSALS
    folders = git("ls-tree","--name-only","-d",obj).splitlines()
    all_tex = [s.split("\t") for s in git("ls-tree","-r",obj).splitlines()
               if s.endswith(".tex")]
    expected = [r["directory"] for r in inventory if r[label]=="yes"]
    require(folders==expected, f"{label} inventory mismatch")
    print(label, rev, sha_at(rev, PROPOSALS), len(folders), "folders", len(all_tex), "TeX files")
    for info, rel in all_tex:
        sha = info.split()[-1]
        if sha not in blobs:
            blobs[sha] = git("cat-file","blob",sha)
        for i,line in enumerate(blobs[sha].splitlines(),1):
            if PATTERN.search(line):
                print("  focused text match",rel,i)
print("distinct TeX blobs across snapshots",len(blobs))

print("\nSource blobs at the main reference and follow-up revisions")
first = dict(REVISIONS)["final"]
last = dict(REVISIONS)["followup"]
for rel in TARGETS:
    initial_shas = {sha_at(rev, SRC+"/"+rel) for _, rev in REVISIONS[:3]}
    require(len(initial_shas) == 1, f"unexpected change in the three earlier snapshots: {rel}")
    before = initial_shas.pop()
    after = sha_at(last, SRC+"/"+rel)
    print(before, after, rel)

rel = "New/Spanning/Bessel/LargeFunction.lean"
def source_at(rev):
    return git("show", rev+":"+SRC+"/"+rel).splitlines()
reference = source_at(first)
followup = source_at(last)
require(reference[227:286] == followup[212:271], "extension helper changed")
require(reference[414:427] == followup[374:387], "witness/length assembly changed")
require("hP.exists_mul_eq_frameCols_and_besselLength_le " in followup[384],
        "missing follow-up call")
print("Direct-period refactor present. The 59-line extension helper and the 13-line witness assembly are byte-for-byte identical at both revisions.")
print("https://github.com/VladimirReshetnikov/ProveIt/blob/"+last+"/"+SRC+"/"+rel+"#L385")

rev = dict(REVISIONS)["final"]
rel = "grh-direct-period-groups/formal/direct-period-groups.patch"
patch = git("show",rev+":"+PROPOSALS+"/"+rel).splitlines()
call = [i for i,s in enumerate(patch,1) if s.startswith(" ") and
        "hP.exists_mul_eq_frameCols_and_besselLength_le " in s]
require(len(call)==1, "unexpected explicit Bessel caller patch context")
print("\nEarlier direct-period patch explicitly retains the length-helper call as unchanged context")
print("https://github.com/VladimirReshetnikov/ProveIt/blob/"+rev+"/"+PROPOSALS+"/"+rel+"#L"+str(call[0]))
print("PASS")
