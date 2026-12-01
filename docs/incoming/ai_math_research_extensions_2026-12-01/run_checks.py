#!/usr/bin/env python3
"""Reproduce exact finite checks; these are not full formal proof checking."""

from pathlib import Path
import json
import subprocess
import sys


def main() -> None:
    root = Path(__file__).resolve().parent
    commands = [
        [sys.executable, str(root / "geometry/code/verify_exact.py")],
        [sys.executable, str(root / "quantum/code/verify_quantum_reductions.py"),
         "--output", str(root / "quantum/code/verification_results.json")],
    ]
    for command in commands:
        subprocess.run(command, cwd=root, check=True)
    geometry = json.loads((root / "geometry/verification_results.json").read_text())
    quantum = json.loads((root / "quantum/code/verification_results.json").read_text())
    if geometry["status"] != "PASS" or quantum["status"] != "PASS":
        raise RuntimeError("A verifier did not report PASS")
    print(json.dumps({
        "status": "PASS",
        "geometry_boolean_checks": geometry["boolean_checks_passed"],
        "geometry_constructed_root_points":
            geometry["checks"]["nontrivial_circuit_known_root_points"],
        "geometry_nonroot_rejections":
            geometry["checks"]["nontrivial_circuit_nonroot_rejections"],
        "quantum_checks": quantum["total_checks"],
        "scope": "Exact finite verification artifacts; not full formal theorem proofs",
    }, indent=2))


if __name__ == "__main__":
    main()
