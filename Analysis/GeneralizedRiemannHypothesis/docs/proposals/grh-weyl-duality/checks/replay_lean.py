#!/usr/bin/env python3
"""Compile and replay the six standalone modules in a configured Lean environment.

Run under 'lake env' in a project with the indicated Mathlib revision built.
The package's working directory is independent of the Lake project.
"""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

source = Path(__file__).resolve().parents[1] / "lean"
lean = shutil.which("lean")
if not lean:
    raise SystemExit("Run this script under 'lake env' with Lean 4.35.0 on PATH.")
prefix = subprocess.check_output([lean, "--print-prefix"], text=True).strip()
checker = Path(prefix) / "bin" / "leanchecker"
paths = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
env = dict(os.environ)
env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env["PATH"]
subprocess.run([lean, "--version"], check=True)
with TemporaryDirectory(prefix="weyl-duality-") as build_dir:
    env["LEAN_PATH"] = os.pathsep.join([build_dir, *paths])
    for file in sorted(source.glob("*.lean")):
        print(file.name, flush=True)
        output = Path(build_dir) / (file.stem + ".olean")
        run = subprocess.run([lean, "-o", output, file.name], cwd=source, env=env,
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        if "sorryAx" in run.stdout:
            raise SystemExit(f"Unexpected axiom in {file.name}")
        subprocess.run([checker, file.stem], cwd=source, env=env, check=True)
        print("leanchecker passed", flush=True)
