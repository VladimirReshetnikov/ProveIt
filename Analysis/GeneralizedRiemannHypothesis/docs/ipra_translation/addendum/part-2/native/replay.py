#!/usr/bin/env python3
"""Build all modules afresh and audit the declared object proofs."""
from __future__ import annotations
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PINS = {
    "ClosedAdapter.lean": "d3f9ed74dbfe94f3e3386fdd38ca70256a005d02",
    "OptionalRoot.lean": "3b0f7e31ec81e5b5af92c34f3a4dde348faa4050",
    "PacketEndpoint.lean": "b9db0b367c30d50d30127eb8373393726ab04472",
    "ObjectEndpoint.lean": "74f0bd1f9f93b563cb6d0b325989088386d2e8cd",
    "sources/PacketLanguage.lean": "82e6f80b4082841dce9bde3a16ee79558b97670c",
    "sources/PolynomialCode.lean": "2febb1407f6ac1d2355e8cb9803ea824dd618306",
}
MODULES = ("ClosedAdapter", "ObjectEndpoint", "PacketEndpoint", "OptionalRoot", "FactorScan", "UnitMask", "FirstLayer", "LinearDivisors", "GuardedBudget", "CountBudget", "QuotientEdge", "ResidueWord")
TERMINALS = {"factorBound", "factorOne", "irredOne", "rootOne", "primeFactorBound", "firstPowerBound", "residueCyclo", "cycloFirst"}

def run() -> None:
    for name, expected in PINS.items():
        data = (HERE / name).read_bytes()
        digest = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if digest != expected:
            raise ValueError(f"Git blob mismatch for {name}")
    adapter = (HERE / "ClosedAdapter.lean").read_text()
    for source in ("PacketLanguage", "PolynomialCode"):
        text = (HERE / "sources" / f"{source}.lean").read_text()
        namespace = text[text.index("namespace LeanProofs"):]
        if namespace not in adapter:
            raise ValueError(f"{source} declarations differ from the pinned module")
    print("Pinned upstream blobs and complete packet namespaces verified.", flush=True)
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if lean is None:
        raise SystemExit("Set LEAN to the Lean 4.32.0 executable or put it on PATH.")
    print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="grh-ipra-") as tmp:
        build = Path(tmp)
        env = {**os.environ, "LEAN_PATH": str(build)}
        found = set()
        signed_receiver = False
        for name in MODULES:
            shutil.copyfile(HERE / (name + ".lean"), build / (name + ".lean"))
            check = subprocess.run(
                [lean, "-o", name + ".olean", name + ".lean"], cwd=build, env=env,
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(check.stdout, end="", flush=True)
            if check.returncode:
                raise SystemExit(check.returncode)
            if name == "OptionalRoot":
                signed_receiver = "'GRHPort.Compiler.packet_from_signed_bounds' depends on axioms: [propext, Quot.sound]" in check.stdout
            for theorem, axioms in re.findall(r"'GRHPort\.Scan\.(\w+)' depends on axioms: \[([^]]*)\]", check.stdout):
                if set(axioms.split(", ")) != {"propext", "Quot.sound"}:
                    raise ValueError(f"Unexpected Lean axiom dependency on {theorem}: {axioms}")
                found.add(theorem)
        if not signed_receiver:
            raise ValueError("Missing inherited signed receiver or unexpected axiom dependencies")
        if found != TERMINALS:
            raise ValueError(f"Unexpected set of audited theorems: {sorted(found)}")
    print("PASS. Inherited signed receiver and eight new object-proof dependency lists verified after a clean build.")

if __name__ == "__main__":
    run()
