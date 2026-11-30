#!/usr/bin/env python3
"""Verify the Fermat-inverse proof and its source dependencies in a fresh directory."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
NATIVE = HERE.parent / "native"
EXPECTED = {"properDivisorRejected", "commonDivisorOne", "fermatInverse", "offOneFromEuclid", "bezoutUnits", "offOneFromBezout"}


def main():
    manifest = json.loads((NATIVE / "sources.json").read_text())
    sources = {}
    for item in manifest["files"]:
        src = NATIVE / "kernel" / item["filename"]
        data = src.read_bytes()
        header = b"blob " + str(len(data)).encode() + b"\x00"
        if hashlib.sha1(header + data).hexdigest() != item["git_blob"]:
            raise RuntimeError(f"Upstream blob mismatch for {src.name}")
        if src.suffix == ".lean":
            sources[src.stem] = src
    sources.update({path.stem: path for path in NATIVE.glob("*.lean")})
    sources["GeometricFilter"] = HERE.parent / "filter" / "GeometricFilter.lean"
    sources["PrimeField"] = HERE / "PrimeField.lean"
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        raise SystemExit("Set LEAN to the Lean 4.32.0 compiler path.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.32.0," not in version:
        raise RuntimeError(f"Expected Lean 4.32.0, received {version}")
    print(version, flush=True)
    print("Pinned dependencies verified at " + manifest["commit"], flush=True)
    with tempfile.TemporaryDirectory(prefix="ipra-prime-field-") as tmp:
        work = Path(tmp)
        built = set()

        def build(name):
            if name in built:
                return
            src = sources[name]
            for dep in re.findall(r"^import (\w+)", src.read_text(), re.MULTILINE):
                if dep in sources:
                    build(dep)
            shutil.copyfile(src, work / src.name)
            result = subprocess.run(
                [lean, "-o", name + ".olean", src.name],
                cwd=work, env=dict(os.environ, LEAN_PATH=tmp),
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if result.returncode:
                raise RuntimeError(f"Could not compile {name}\n" + result.stdout)
            if name == "PrimeField":
                audits = re.findall(r"'GRHPort\.PrimeField\.(\w+)' depends on axioms: \[([^\]]*)\]", result.stdout)
                if {a for a, _ in audits} != EXPECTED or any(
                    set(deps.split(", ")) != {"propext", "Quot.sound"} for _, deps in audits
                ):
                    raise RuntimeError(f"Unexpected declaration audit\n{result.stdout}")
                print(result.stdout, end="")
            built.add(name)

        build("PrimeField")
        print(f"PASS — {len(built)} modules rebuilt, {len(EXPECTED)} declarations audited.")


if __name__ == "__main__":
    main()
