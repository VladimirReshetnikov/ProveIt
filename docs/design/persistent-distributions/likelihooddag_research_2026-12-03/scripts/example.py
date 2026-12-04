#!/usr/bin/env python3
from fractions import Fraction as F
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from likelihooddag import Arena, LikelihoodIndex

arena = Arena()
p = arena.repeat(arena.build([1, 2]), 29)
q = arena.repeat(arena.build([2, 1]), 29)
pair = LikelihoodIndex(p, q)
rng = Random(20261203)
print("Logical coordinates:", p.length)
print("Compiled states:", pair.stats["states"])
print("TV(P,Q):", pair.h(1))
print("Residual draws at t=1:", [pair.sample(1, rng) for _ in range(8)])
for t in (F(0), F(1, 2), F(1), F(3, 2), F(2)):
    print(f"H({t}) = {pair.h(t)}")
new_p = arena.assign(p, 17, F(7, 3))
new_pair = LikelihoodIndex(new_p, q)
print("After one point edit, compiled states:", new_pair.stats["states"])
assert pair.h(1) == F(1, 3)
print("The earlier pair remains valid.")

