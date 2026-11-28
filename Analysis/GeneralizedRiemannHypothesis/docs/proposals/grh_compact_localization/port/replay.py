"""Compile the adapter with selected verbatim declarations from the pinned project.

Usage: python replay.py PATH/TO/Lean/grh/src PATH/TO/PINNED/MATHLIB
The project's Lean toolchain must be on PATH. The Mathlib checkout needs oleans
for the imports below. No ProveIt oleans are needed. This checks the original
algebraic lemmas used by the adapter as well as the three new declarations.
"""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("src", type=Path)
parser.add_argument("mathlib", type=Path)
args = parser.parse_args()
mathlib = args.mathlib.resolve()
base = Path(__file__).resolve().parent
pin = "56a005855ea17e0b0958f73ec801ae140b0a1679"
actual = subprocess.check_output(["git", "-C", mathlib, "rev-parse", "HEAD"], text=True).strip()
if actual != pin:
    raise SystemExit(f"Expected Mathlib {pin}, found {actual}")
print("Mathlib", actual, flush=True)
subprocess.run(["lean", "--version"], check=True)

def excerpt(name, sha256, ranges):
    data = (args.src / name).read_bytes()
    got = hashlib.sha256(data).hexdigest()
    if got != sha256:
        raise SystemExit(f"{name}: expected {sha256}, found {got}")
    print(f"{name} sha256={got} lines={ranges}", flush=True)
    lines = data.decode("utf-8").splitlines(keepends=True)
    return "\n".join("".join(lines[a-1:b]) for a, b in ranges)

imports = """import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
"""
pieces = [
    imports,
    excerpt("Lib/General/LinearAlgebra/MatrixPolynomials.lean",
            "90e8df12e392f7079a1ae27e0921c050bea9660eef7bc47b14332cc05d93350e",
            [(105, 110), (145, 151)]),
    "end New",
    excerpt("Lib/General/LinearAlgebra/IdempotentRadical.lean",
            "b099bbf00641fafd0609d47e21401d250c5e06ee94cbc7b2dd61a1c1dfb0d778",
            [(12, 92), (100, 186)]),
    "namespace New\nopen Matrix Polynomial",
    excerpt("Lib/Adelic/TraceFormula/CoprimeFactors.lean",
            "1146b710b50ef0a54ceeb42184237de01252a608f162e90ba4cc81d35362e6f8",
            [(175, 180), (192, 196), (210, 213), (307, 317)]),
    "end Projector\nend New",
]
source = (base / "ProjectorAdapter.lean").read_text()
project_import, body = source.split("\n", 1)
assert project_import == "import Lib.Adelic.TraceFormula.CoprimeFactors"
pieces.append(body)
with tempfile.TemporaryDirectory() as tmp:
    file = Path(tmp) / "Replay.lean"
    file.write_text("\n".join(pieces))
    env = os.environ.copy()
    search_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=mathlib, text=True).strip()
    env["LEAN_PATH"] = tmp + os.pathsep + search_path
    result = subprocess.run(
        ["lean", "-R", tmp, "-o", str(Path(tmp) / "Replay.olean"), str(file)],
        cwd=mathlib, env=env, stdout=subprocess.PIPE, text=True, check=True)
    print(result.stdout, end="")
    if "sorryAx" in result.stdout:
        raise SystemExit("Incomplete proof detected in axiom output")
    subprocess.run(["leanchecker", "Replay"], cwd=mathlib, env=env, check=True)
    print("Source excerpts and adapter passed leanchecker.")
