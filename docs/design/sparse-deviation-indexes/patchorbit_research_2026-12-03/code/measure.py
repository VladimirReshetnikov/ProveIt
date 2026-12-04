"""Reproducible structural counters, not wall-clock speed benchmarks."""
from __future__ import annotations
import csv
import json
import random
from pathlib import Path
from patchorbit import PatchOrbit

OUT = Path(__file__).resolve().parents[1] / "results"


def ambient_run(n):
    # Stretch one fixed baseline chain.  All logical labels preserve the
    # same order. Queries use first-hit/orbit, so control decisions depend
    # on topology, not on stretched edge lengths.
    p = PatchOrbit([0] + list(range(n - 1)))
    step = n // 64
    vertex = lambda x: x * step
    sources = list(range(2, 62, 4))
    for x in sources:
        p.set_successor(vertex(x), vertex(x + 2))
    rng = random.Random(73112)
    for i in range(512):
        x = sources[i % len(sources)]
        if i % 5 == 0:
            p.restore(vertex(x))
        else:
            p.set_successor(vertex(x), vertex(rng.randrange(64)))
        a, b = rng.randrange(64), rng.randrange(64)
        p.first_hit(vertex(a), vertex(b))
        p.orbit(vertex(a))
    for x in sources:
        p.restore(vertex(x))
    assert p.support == 0 and not p.parent
    return dict(n=n, **p.counters())


def support_run(k):
    n = 8192
    p = PatchOrbit([0] + list(range(n - 1)))
    sources = [4 * i + 2 for i in range(k)]
    for x in sources:
        p.set_successor(x, x + 2)
    before = p.counters()
    rng = random.Random(229)
    for i in range(1000):
        x = sources[i % k]
        p.set_successor(x, 4 * rng.randrange(k) + 3)
        p.jump(rng.randrange(n), 10**18 + i)
        p.orbit(rng.randrange(n))
    after = p.counters()
    operations = after["operations"] - before["operations"]
    row = {"n": n, "k": k, "operations": operations,
           "live_nodes": after["live_nodes"], "peak_nodes": after["peak_nodes"],
           "max_edit_arc_changes": after["max_edit_arc_changes"]}
    for name in ("rotations", "accesses", "selection_steps", "arc_changes", "avl_comparisons"):
        row[name] = after[name] - before[name]
        row[name + "_per_op"] = row[name] / operations
    return row


def write_csv(path, rows):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def main():
    OUT.mkdir(exist_ok=True)
    ambient = [ambient_run(n) for n in (256, 1024, 4096, 16384)]
    comparable = [dict(row, n=0) for row in ambient]
    assert all(row == comparable[0] for row in comparable), "ambient topology counters changed"
    support = [support_run(k) for k in (1, 4, 16, 64, 256, 1024)]
    write_csv(OUT / "ambient_size.csv", ambient)
    write_csv(OUT / "live_support.csv", support)
    summary = {"ambient_size": ambient, "live_support": support,
               "interpretation": "Counts exclude baseline preprocessing; each ambient transcript has identical topology. No wall-clock speed or global novelty claim."}
    (OUT / "measurements.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()

