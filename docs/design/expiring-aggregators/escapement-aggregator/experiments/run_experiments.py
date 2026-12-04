"""Operation-count experiments for the Escapement.

Writes experiments/results/density.csv and experiments/results/horizon.csv.
Every run is deterministic (fixed seeds).  The monoid is (N, +) wrapped in a
counter, so the numbers are exact counts of monoid operations.

Run:  python3 experiments/run_experiments.py [output directory]
"""

import csv
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "src"))

from baselines import SlotTree  # noqa: E402
from escapement import Escapement, tick_bound, value_bound  # noqa: E402
from hourglass import Hourglass  # noqa: E402


class CountingAdd:
    def __init__(self):
        self.count = 0

    def __call__(self, a, b):
        self.count += 1
        return a + b


def make(structure, op, w):
    if structure.startswith("escapement"):
        return Escapement(op, horizon=w, order=int(structure[-1]))
    if structure == "hourglass":
        return Hourglass(op)
    if structure == "slot_tree":
        return SlotTree(op)
    raise KeyError(structure)


def sampler(kind, w, rng):
    if kind == "uniform":
        return lambda: rng.randrange(1, w + 1)
    if kind == "loguniform":
        top = math.log2(w)
        return lambda: min(w, int(2 ** rng.uniform(0, top)))
    if kind == "jitter":                      # within 25 % of the horizon
        return lambda: w - rng.randrange(0, w // 4)
    raise KeyError(kind)


def run(structure, kind, w, density, warm=2, measure=4, seed=1):
    """Tick-driven steady state: `density` insertions per tick on average, a query after
    every insertion burst and after every tick.  Returns counts over the measured ticks."""
    rng = random.Random(seed)
    op = CountingAdd()
    s = make(structure, op, w)
    draw = sampler(kind, w, rng)
    whole = int(density)
    frac = density - whole
    n = 0
    ops0 = n0 = 0
    checksum = 0
    ticks = (warm + measure) * w
    for t in range(1, ticks + 1):
        if t == warm * w + 1:
            ops0, n0 = op.count, n
        k = whole + (rng.random() < frac)
        now = t - 1
        for _ in range(k):
            s.insert(1, now + draw())
            n += 1
        s.query()
        s.advance(t)
        q = s.query()
        checksum += q or 0
    return {"ops": op.count - ops0, "values": n - n0, "ticks": measure * w, "checksum": checksum}


def main(out):
    os.makedirs(out, exist_ok=True)
    t0 = time.time()

    structures = ["escapement1", "escapement2", "escapement3", "hourglass", "slot_tree"]
    rows = []
    w = 1024
    for kind in ("uniform", "loguniform", "jitter"):
        for density in (0.25, 1, 4, 16, 64):
            sums = set()
            for st in structures:
                r = run(st, kind, w, density)
                sums.add(r["checksum"])
                order = int(st[-1]) if st.startswith("escapement") else 0
                rows.append({
                    "lifetimes": kind, "horizon": w, "density": density, "structure": st,
                    "values": r["values"], "ticks": r["ticks"], "ops": r["ops"],
                    "ops_per_value": round(r["ops"] / r["values"], 4),
                    "ops_per_tick": round(r["ops"] / r["ticks"], 4),
                    "bound_per_value": (round(value_bound(order)
                                              + (tick_bound(order, w) + 2) / density, 4)
                                        if order else ""),
                })
            assert len(sums) == 1, "structures disagree"
            print(f"density {kind} {density}: done [{time.time() - t0:.0f}s]", flush=True)
    with open(os.path.join(out, "density.csv"), "w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0]))
        wr.writeheader()
        wr.writerows(rows)

    rows = []
    for e in range(6, 17, 2):
        w = 1 << e
        sums = set()
        for st in ("escapement1", "escapement2", "escapement3", "hourglass"):
            r = run(st, "loguniform", w, 4, warm=2, measure=2)
            sums.add(r["checksum"])
            order = int(st[-1]) if st.startswith("escapement") else 0
            rows.append({
                "lifetimes": "loguniform", "horizon": w, "density": 4, "structure": st,
                "values": r["values"], "ticks": r["ticks"], "ops": r["ops"],
                "ops_per_value": round(r["ops"] / r["values"], 4),
                "ops_per_tick": round(r["ops"] / r["ticks"], 4),
                "tick_bound": round(tick_bound(order, w) + 2, 4) if order else "",
                "value_bound": value_bound(order) if order else "",
            })
        assert len(sums) == 1, "structures disagree"
        print(f"horizon 2^{e}: done [{time.time() - t0:.0f}s]", flush=True)
    with open(os.path.join(out, "horizon.csv"), "w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0]))
        wr.writeheader()
        wr.writerows(rows)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "results"))
