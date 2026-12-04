"""Count persistent editing work; this is not a dynamic-query benchmark."""
from pathlib import Path
import csv
import json
import random
import time

from projective import PrimeField
from rope import MobiusRope


def main():
    output = Path(__file__).resolve().parents[1] / "results"
    output.mkdir(exist_ok=True)
    rng = random.Random(20261203)
    rows = []
    for n in [64, 256, 1024, 4096, 16384]:
        arena = MobiusRope(PrimeField(101))
        data = [rng.randrange(101) for _ in range(n)]
        base = arena.make(data)
        start_created = arena.points.created + arena.tokens.created
        start_repairs = arena.repair_candidates
        start = time.perf_counter()
        version = arena.act_range(base, n // 5, 4 * n // 5, (1, 3, 1, 5))
        elapsed = time.perf_counter() - start
        created = arena.points.created + arena.tokens.created - start_created
        repairs = arena.repair_candidates - start_repairs
        # Validation is outside both the timing and allocation counts.
        arena.check(version)
        assert arena.values(base) == tuple(data)
        assert repairs <= 24
        rows.append({
            "n": n,
            "coordinate_height": base.coords.height,
            "nodes_created_by_range_action": created,
            "repair_candidates_both_orientations": repairs,
            "seconds": elapsed,
        })
    payload = {
        "status": "passed",
        "seed": 20261203,
        "scope": "Exact AVL editing prototype; field operations and Python overhead are not unit-time machine measurements. Counts exclude subsequent validation. No claim to benchmark GKK.",
        "rows": rows,
    }
    (output / "update_counts.json").write_text(json.dumps(payload, indent=2) + "\n")
    with (output / "update_counts.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
