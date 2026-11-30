"""Regenerate and check the universal exponent-splitting certificate and controls."""
import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from make_prime_certificate import certificate

BASE = Path(__file__).resolve().parent
CHECKER = BASE / "raw_checker.py"
CHECKER_SHA256 = "6af3134ce7c917d54b77ce552038ac23bac359b2b77ef78b181ddde291848556"

def replay(name, data, expected_status):
    proc = subprocess.run([sys.executable, str(CHECKER)], input=json.dumps(data),
                          text=True, capture_output=True, check=False)
    if proc.returncode != expected_status:
        raise RuntimeError(f"{name} returned {proc.returncode}: {proc.stderr}")
    if expected_status == 0 and proc.stdout != "ACCEPT\n":
        raise RuntimeError(f"{name} returned an unexpected acceptance message")
    print(f"{name}: {'ACCEPT' if proc.returncode == 0 else 'REJECT'}")

def main():
    if hashlib.sha256(CHECKER.read_bytes()).hexdigest() != CHECKER_SHA256:
        raise RuntimeError("upstream raw checker digest mismatch")
    data = json.loads((BASE / "prime_exponent_native.json").read_text())
    if data != certificate():
        raise RuntimeError("certificate differs from generator")
    replay("universal prime-power update (four free inputs, no premises)", data, 0)
    wrong = copy.deepcopy(data)
    wrong["goal"][2] = ["s", wrong["goal"][2]]
    replay("successor added to right side", wrong, 1)
    missing = copy.deepcopy(data)
    missing["proof"][2][2] = None
    replay("inductive step omitted", missing, 1)

if __name__ == "__main__":
    main()
