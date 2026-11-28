#!/usr/bin/env python3
"""Reproduce the physical-line census and the lexical caller checks on the pinned source."""
import argparse
from collections import deque
from hashlib import sha1
from pathlib import Path
import re


TARGET = "Lib/LocalGL/Green/CuspidalFunctions.lean"
BLOB = "33e3b10ed6f568614c5d1304384951014df74581"
ZONES = [
    (62, 88, "Crapo complementation", "optional general lemma"),
    (107, 132, "Moebius support", "derive from the socle formula"),
    (144, 194, "block averaging", "replace proof, preserve simp interface"),
    (240, 251, "cuspidality", "derive from block averaging of marked sums"),
    (296, 361, "all-cuspidal primary support", "optional general lemma"),
    (369, 403, "Green scalar comparison", "use explicit primary formula"),
    (450, 464, "quotient inversion helper", "specific to the interpolation proof"),
    (473, 549, "interpolation at scalar endomorphisms", "use primary factor"),
    (592, 607, "centralizer product manipulation", "simplify only numerical comparison"),
    (674, 734, "pointwise induction and transporter sum", "replace inner-product proof"),
]
SYMBOLS = [
    "crapo_complementation", "isSemisimple_of_moebius_ne_zero", "blockAverage_mulMoebius",
    "exists_charpoly_eq_pow", "greenCuspidal_simClassOf_eq_mul", "isCuspidal_greenCuspidal",
    "sum_moebius_endOnQuot_eq_zero_of_ne_top", "moebius_and_greenCuspidal_lsmul",
    "moebius_simClassOf_lsmul", "mulMoebius_greenCuspidal_lsmul", "exists_conj_mulLeft_eq",
    "rankInner_greenCuspidal_mulMoebius", "charpoly_eq_pow_of_isNilpotent", "card_GL_eq_prod",
    "greenCuspidal_mul_constOne", "blockAverage_mul", "skew_mul",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path, help="ProveIt's Analysis/GeneralizedRiemannHypothesis/Lean/grh/src")
    root = parser.parse_args().src
    data = (root / TARGET).read_bytes()
    digest = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if digest != BLOB:
        raise SystemExit("Census requires the pinned CuspidalFunctions.lean blob: " + BLOB)
    print(f"Blob {digest}\n{len(data.splitlines())} physical lines\n")
    for first, last, name, action in ZONES:
        print(f"{first:3}–{last:3}  {last - first + 1:3}  {name} ({action})")
    print(f"Selected physical lines: {sum(b-a+1 for a,b,_,_ in ZONES)}")
    print("These are disjoint spans including statements and in-proof comments. They are not net deletions.\n")
    tau = root / "Lib/LocalGL/Green/TauFunctions.lean"
    tau_bytes = tau.read_bytes()
    tau_digest = sha1(b"blob " + str(len(tau_bytes)).encode() + b"\0" + tau_bytes).hexdigest()
    assert tau_digest == "98f831aa6b2892b2ac2a5f0358a2c121a2c040bc"
    print("Downstream identity-evaluation port (TauFunctions.lean):")
    print("  673–742   70  Five private definitions/proofs and their documentation")
    print("  758–785   28  Recovering the identity value from an inner product")
    print("  Keep the public statement at 752–756 and the bound at 786–797.")
    print("  Total 98 physical lines, giving 484 across both files.\n")
    print("Other-module literal matches (including comments, excluding defining module for each symbol).")
    files = sorted(root.rglob("*.lean"))
    pattern = re.compile(r"(?<!\w)(" + "|".join(SYMBOLS) + r")(?!\w)")
    matches = {name: [] for name in SYMBOLS}
    for file in files:
        path = file.relative_to(root).as_posix()
        for number, line in enumerate(file.read_text().splitlines(), 1):
            for name in set(pattern.findall(line)):
                defining = TARGET if name not in {"blockAverage_mul", "skew_mul"} else "Lib/LocalGL/Green/HallAlgebra.lean"
                if path != defining:
                    matches[name].append(f"{path}:{number}")
    for name, hits in matches.items():
        print(name)
        print("  " + ("\n  ".join(hits) if hits else "(none)"))
    print("\nShortest import path from Main to the audited module.")
    target = TARGET[:-5].replace("/", ".")
    queue = deque([["Main"]])
    visited = {"Main"}
    while queue:
        trail = queue.popleft()
        current = trail[-1]
        if current == target:
            print(" -> ".join(trail))
            return
        path = root / (current.replace(".", "/") + ".lean")
        if path.is_file():
            for module in re.findall(r"^import\s+([\w.]+)", path.read_text(), re.M):
                if module not in visited:
                    queue.append([*trail, module])
                    visited.add(module)
    raise RuntimeError("No import path found")


if __name__ == "__main__":
    main()
