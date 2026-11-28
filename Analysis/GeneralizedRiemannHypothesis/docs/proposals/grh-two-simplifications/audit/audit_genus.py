"""Audit import closures at immutable Git objects. Run with an existing ProveIt checkout."""
from pathlib import Path
import json
import re
import subprocess
import sys

REV = "9728890ff07679e97537b5c8ff90a9c948f867b7"
REFRESH = "327cb09cfd6f1d98bfeb7969d1feae261d164469"
PREFIX = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/src"
TARGET = "New.UpperBound.Size.ClassCount"
DROP = "New.Spanning.RemainingTerms.Box"
REUSE = ["Lib.General.Measure.HaarModulus", "Lib.Adelic.Adeles.IdeleModulus",
         "Lib.General.LinearAlgebra.MinorProducts", "Lib.General.NumberTheory.SUnitsAndClassNumber"]
root = Path(sys.argv[1]).resolve()
def git(*args):
    return subprocess.check_output(["git", "-C", str(root), *args])
files = git("ls-tree","-r",REV,PREFIX).splitlines()
objects = {}
for line in files:
    mode, kind, oidpath = line.split(b" ", 2)
    oid, path = oidpath.decode().split("\t")
    if kind == b"blob" and path.endswith(".lean"):
        name = path[len(PREFIX)+1:-5].replace("/", ".")
        objects[name] = oid
# Batch by object ID so the check remains pinned if another checkout advances.
batch = subprocess.Popen(["git","-C",str(root),"cat-file","--batch"],
                         stdin=subprocess.PIPE,stdout=subprocess.PIPE)
imports = {}
for name, oid in objects.items():
    batch.stdin.write((oid+"\n").encode())
    batch.stdin.flush()
    size = int(batch.stdout.readline().split()[2])
    raw = batch.stdout.read(size)
    assert batch.stdout.read(1) == b"\n"
    imports[name] = [s[7:].strip() for s in raw.decode().splitlines() if s.startswith("import ")]
batch.stdin.close()
assert batch.wait() == 0

def closure(dropped=False):
    seen = set()
    todo = [TARGET]
    while todo:
        n = todo.pop()
        if n in seen or n not in imports:
            continue
        seen.add(n)
        todo.extend(i for i in imports[n] if (n,i) != (TARGET,DROP) or not dropped)
    return seen

old, new = closure(), closure(True)
assert set(REUSE) <= new
assert (len(old), len(new)) == (266,258)
interest = [TARGET, DROP, "New.UpperBound.Size.Estimates", "Lib.Adelic.Reduction.FirstMinimumShortBases",
            *REUSE]
same = {}
for name in interest:
    path = PREFIX + "/" + name.replace(".", "/") + ".lean"
    oid2 = git("rev-parse", REFRESH+":"+path).decode().strip()
    same[name] = objects[name] == oid2
    assert same[name]
print(json.dumps({"initial_revision":REV,"comparison_revision":REFRESH,
    "unchanged_target_and_inputs":same, "old_import_closure":len(old),
    "after_dropping_box_import":len(new), "removed_from_classcount_closure":sorted(old-new)},
    indent=2))
