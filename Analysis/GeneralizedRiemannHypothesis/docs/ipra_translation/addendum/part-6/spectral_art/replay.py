"""Replay both Lean modules and the finite examples using a pinned ProveIt checkout."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys


def run(command, directory, env):
    result = subprocess.run(command, cwd=directory, check=True, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
    print(result.stdout, end="")
    return result.stdout


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path, help="ProveIt root Lake project")
    cli.add_argument("--lake", default="lake")
    args = cli.parse_args()
    root = args.root.resolve()
    here = Path(__file__).resolve().parent
    pins = json.loads((here / "inputs.json").read_text())
    ordered = dict(pins["configuration"])
    ordered.update({row["path"]: row["git_blob"] for row in pins["project_modules"].values()})
    for rel, blob in ordered.items():
        data = (root / rel).read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if actual != blob:
            raise ValueError(f"ProveIt input differs at {rel}")
    print(f"Matched {len(ordered)} ProveIt input files at {pins['commit']}.")
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    env = dict(os.environ)
    env["PATH"] = str(lake.parent) + os.pathsep + env["PATH"]
    run([str(lake), "build", "IPRADerivations.Core.Gcd", "IPRADerivations.Core.Integers"],
        root, env)
    run([str(lake), "env", "lean", "--version"], root, env)
    checks = [
        ("SaturatedRows.lean", ["SaturatedRows.diagonal_iff"], "[propext]"),
        ("ObjectRows.lean", ["GRHPort.LocalRows." + s for s in
         ("lowerRow", "raiseRow", "pivotRow", "diagonalPacket", "indexedDiagonal")],
         "[propext, Classical.choice, Quot.sound]"),
    ]
    for filename, names, allowed in checks:
        result = run([str(lake), "env", "lean", str(here / filename)], root, env)
        for name in names:
            if f"'{name}' depends on axioms: {allowed}" not in result:
                raise ValueError(f"Unexpected axiom audit for {name}")
    run([sys.executable, str(here / "local_rows.py")], here, env)


if __name__ == "__main__":
    main()
