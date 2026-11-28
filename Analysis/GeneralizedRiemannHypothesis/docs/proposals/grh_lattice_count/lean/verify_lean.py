#!/usr/bin/env python3
"""Compile and replay the finite module lemmas and the source-specialized zeta lemma.

Usage: python3 verify_lean.py PATH/TO/ProveIt PATH/TO/mathlib4
Run with the pinned project's Lean and Lake on PATH. The script builds
only the specified source section and the new lemmas, using a temporary directory.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REGION = ("section SubmoduleZeta\n", "end SubmoduleZeta\n")
SOURCE = "Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/New/Spanning/RemainingTerms/Discriminants.lean"
IMPORTS = """import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import ConsecutiveZeta

noncomputable section
namespace New.Filling
open Module ENNReal
"""

def main():
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    repo, mathlib = (Path(s).resolve() for s in sys.argv[1:])
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip()
    print(f"mathlib {revision}", flush=True)
    source = (repo / SOURCE).read_text()
    first = source.index(REGION[0])
    last = source.index(REGION[1], first) + len(REGION[1])
    port = (HERE / "ConsecutiveZetaPort.lean").read_text()
    body = port.split("import ConsecutiveZeta\n", 1)[1]
    with tempfile.TemporaryDirectory() as name:
        temp = Path(name)
        core = temp / "ConsecutiveZeta.lean"
        core.write_bytes((HERE / core.name).read_bytes())
        finite = temp / "FiniteCokernel.lean"
        finite.write_bytes((HERE / finite.name).read_bytes())
        print("ProveIt recursion section SHA-256", hashlib.sha256(source[first:last].encode()).hexdigest(), flush=True)
        check = temp / "CheckPort.lean"
        check.write_text(IMPORTS + source[first:last] + "\nend New.Filling\nend\n" + body)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(temp) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
        base = ["lake", "env", "lean", "-R", str(temp)]
        subprocess.run(["lake", "env", "lean", "--version"], cwd=mathlib, env=env, check=True)
        for module in (finite, core, check):
            subprocess.run(base + ["-o", str(module.with_suffix(".olean")), str(module)],
                           cwd=mathlib, env=env, check=True)
            subprocess.run(["lake", "env", "leanchecker", module.stem],
                           cwd=mathlib, env=env, check=True)
            print(f"Compiled {module.name} and replayed {module.stem} with leanchecker.", flush=True)

if __name__ == "__main__":
    main()
