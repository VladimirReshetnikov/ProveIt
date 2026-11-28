#!/usr/bin/env python3
"""Compile the two standalone Lean components and record reproducible evidence.

With a Lake project already initialized, run this without flags.  To reuse a
pinned local cache, pass --lean /path/to/lean and --mathlib /path/to/mathlib.
--mathlib may be repeated to layer a partial cache over another pinned cache.
No dependency checkout is modified by this script.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


MATHLIB_REVISION = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=shutil.which("lean"))
    parser.add_argument("--mathlib", action="append", type=Path, default=[])
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    if not args.lean:
        parser.error("Lean is not on PATH; supply --lean")
    caches = args.mathlib or [root / ".lake/packages/mathlib"]
    paths = [root]
    revisions = []
    for cache in caches:
        source_root = (cache / "Mathlib.lean").resolve().parent
        revision = subprocess.run(
            ["git", "rev-parse", "HEAD"], cwd=source_root,
            text=True, capture_output=True, check=True,
        ).stdout.strip()
        if revision != MATHLIB_REVISION:
            parser.error(f"Unexpected mathlib revision at {source_root}: {revision}")
        revisions.append({"cache": str(cache), "source_revision": revision})
        paths.append(cache / ".lake/build/lib/lean")
        package_root = cache / ".lake/packages"
        if package_root.is_dir():
            paths.extend(
                p / ".lake/build/lib/lean"
                for p in sorted(package_root.iterdir())
                if (p / ".lake/build/lib/lean").is_dir()
            )
    # In a downstream Lake project, package caches live next to mathlib.
    project_packages = root / ".lake/packages"
    if project_packages.is_dir():
        paths.extend(
            p / ".lake/build/lib/lean"
            for p in sorted(project_packages.iterdir())
            if (p / ".lake/build/lib/lean").is_dir()
        )
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in dict.fromkeys(paths))
    version = subprocess.run(
        [args.lean, "--version"], text=True, capture_output=True, check=True
    ).stdout.strip()
    records = []
    for filename in ("BalancedCore.lean", "ProjectionCore.lean"):
        source = root / filename
        artifact = source.with_suffix(".olean")
        result = subprocess.run(
            [args.lean, "-o", str(artifact), str(source)],
            cwd=root, env=env, text=True, capture_output=True,
        )
        output = result.stdout + result.stderr
        source.with_suffix(".compile.log").write_text(output)
        record = {
            "source": filename,
            "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "exit_code": result.returncode,
            "contains_sorryAx": "sorryAx" in output,
            "output": output,
        }
        records.append(record)
        print(f"{filename}: exit {result.returncode}")
        print(output, end="")
    evidence = {
        "lean_version": version,
        "mathlib_revision": MATHLIB_REVISION,
        "cache_sources": revisions,
        "components": records,
    }
    (root / "check_results.json").write_text(json.dumps(evidence, indent=2) + "\n")
    return int(any(r["exit_code"] != 0 or r["contains_sorryAx"] for r in records))


if __name__ == "__main__":
    sys.exit(main())
