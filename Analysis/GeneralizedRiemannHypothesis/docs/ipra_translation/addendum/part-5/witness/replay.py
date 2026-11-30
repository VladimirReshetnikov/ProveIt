#!/usr/bin/env python3
"""Rebuild the two bounded witness programs and their source dependencies in a fresh directory."""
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
EXPECTED = {"diskHit", "packetHit", "forward", "reverse", "positiveRow", "diskFoundAt", "packetFoundAt"}


def main():
    sources = {}
    commit = None
    for manifest_path, src_root in ((NATIVE / "sources.json", NATIVE / "kernel"),
                                    (HERE / "sources.json", HERE / "upstream")):
        manifest = json.loads(manifest_path.read_text())
        if commit is not None and manifest["commit"] != commit:
            raise RuntimeError("Upstream revisions disagree")
        commit = manifest["commit"]
        for item in manifest["files"]:
            src = src_root / item["filename"]
            data = src.read_bytes()
            header = b"blob " + str(len(data)).encode() + b"\x00"
            if hashlib.sha1(header + data).hexdigest() != item["git_blob"]:
                raise RuntimeError(f"Upstream blob mismatch for {src.name}")
            if src.suffix == ".lean":
                sources[src.stem] = src
    sources["BoundedTransfers"] = HERE / "BoundedTransfers.lean"
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        raise SystemExit("Set LEAN to the Lean 4.32.0 compiler path.")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.32.0," not in version:
        raise RuntimeError(f"Expected Lean 4.32.0, received {version}")
    print(version, flush=True)
    print("Pinned dependencies verified at " + manifest["commit"], flush=True)
    with tempfile.TemporaryDirectory(prefix="ipra-bounded-transfers-") as tmp:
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
            if name == "BoundedTransfers":
                audits = re.findall(r"'GRHPort\.BoundedTransfers\.(\w+)' depends on axioms: \[([^\]]*)\]", result.stdout)
                actual = {theorem: set(deps.split(", ")) for theorem, deps in audits}
                expected = {theorem: {"propext", "Classical.choice", "Quot.sound"}
                            for theorem in EXPECTED}
                expected["positiveRow"] = {"propext", "Quot.sound"}
                if actual != expected:
                    raise RuntimeError(f"Unexpected declaration audit\n{result.stdout}")
                print(result.stdout, end="")
            built.add(name)

        build("BoundedTransfers")
        print(f"PASS — {len(built)} modules rebuilt, {len(EXPECTED)} declarations audited.")


if __name__ == "__main__":
    main()
