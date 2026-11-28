#!/usr/bin/env python3
"""Replay the identity adapter against exact definitions from the pinned source."""
import argparse
from hashlib import sha1
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("src", type=Path, help="Lean/grh/src in ProveIt")
parser.add_argument("mathlib", type=Path, help="configured mathlib checkout")
args = parser.parse_args()
source = (args.src / "Lib/LocalGL/Green/HallAlgebra.lean").read_bytes()
blob = sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
assert blob == "2dc7ef511692b0144e6b2e0da0bab888ec492397", "unexpected source version"
lines = source.decode().splitlines()
def section(first, last):
    return "\n".join(lines[first-1:last]) + "\n"

adapter = Path(__file__).with_name("GreenIdentityPort.lean").read_text()
head, body = adapter.split("\n", 1)
assert head == "import Lib.LocalGL.Green.HallAlgebra"
prefix = """import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
noncomputable section
namespace New
open Module Quot
variable (k : Type*) [Field k]
"""
exact = (section(64,66) + section(74,75) + section(81,81) + section(87,87) +
         "variable {g} (W : StableSubspace g)\n" + section(92,92) + section(95,96))
print("Source blob", blob, flush=True)
with TemporaryDirectory() as tmp:
    path = Path(tmp) / "IdentityReplay.lean"
    path.write_text(prefix + exact + "\nend New\n" + body)
    subprocess.run(["lake", "env", "lean", str(path)], cwd=args.mathlib, check=True)
