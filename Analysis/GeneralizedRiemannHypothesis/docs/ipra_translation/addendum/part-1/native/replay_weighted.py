"""Rebuild the proof and pin the submitted mathematical sequent independently.

Runs the unmodified goal-directed checker in its own process. The expression
builder below only states sequents; it cannot generate proof steps.
"""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from build_weighted import make

ROOT = Path(__file__).resolve().parent
CHECKER_SHA = "6af3134ce7c917d54b77ce552038ac23bac359b2b77ef78b181ddde291848556"
PROOF_SHA = {
    "weighted_identity": "f8955dbc7d5532709af76e5f5453954a32ee2930a2d91a3b37c9a91180c99550",
    "weighted_slack": "7f576fe810a800c7bfa26663a79f7ed9685ebb9b1e23ec53a6bdcb552e5b3695",
}


def variable(position):
    return lambda depth: ["v", position + depth]


def plus(x, y):
    return lambda depth: ["i", y(depth), x(depth), ["s", ["v", 0]]]


def times(x, y):
    def term(depth):
        body = ["i", x(depth + 1), ["v", 0], ["s", ["v", 0]]]
        return ["i", y(depth), ["z"], body]
    return term


def equality(x, y):
    return ["=", x(0), y(0)]


def expected(witnessed):
    r, s, a, b, u, v, U, V = map(variable, range(8))
    weighted_terms = plus(times(r, a), times(s, b))
    weighted_errors = plus(times(r, u), times(s, v))
    combined = plus(weighted_terms, weighted_errors)
    if witnessed:
        return (8, [equality(plus(a, u), U), equality(plus(b, v), V)],
                equality(combined, plus(times(r, U), times(s, V))))
    return (6, [], equality(plus(times(r, plus(a, u)), times(s, plus(b, v))),
                            combined))


def checked(packet, accept):
    result = subprocess.run([sys.executable, "-B", str(ROOT / "raw_checker.py")],
                            input=json.dumps(packet), text=True, capture_output=True)
    if accept:
        assert result.returncode == 0 and result.stdout == "ACCEPT\n", result
    else:
        assert result.returncode == 1 and not result.stdout and not result.stderr, result


def main():
    fingerprint = lambda data: hashlib.sha256(data).hexdigest()
    assert fingerprint((ROOT / "raw_checker.py").read_bytes()) == CHECKER_SHA
    for name, digest in PROOF_SHA.items():
        witnessed = name == "weighted_slack"
        raw = (ROOT / (name + ".json")).read_bytes()
        assert fingerprint(raw) == digest
        packet = json.loads(raw)
        rebuilt = json.dumps(make(witnessed), separators=(",", ":")) + "\n"
        assert raw == rebuilt.encode("ascii")
        assert (packet["variables"], packet["context"], packet["goal"]) == expected(witnessed)
        checked(packet, True)
        altered = deepcopy(packet)
        altered["goal"][2] = ["s", altered["goal"][2]]
        checked(altered, False)
        no_proof = {**packet, "proof": None}
        checked(no_proof, False)
        for i in range(len(packet["context"])):
            missing = deepcopy(packet)
            missing["context"].pop(i)
            checked(missing, False)
        controls = 2 + len(packet["context"])
        print(f"{name}: sequent pinned, digest matched, ACCEPT, {controls} controls rejected")


if __name__ == "__main__":
    main()
