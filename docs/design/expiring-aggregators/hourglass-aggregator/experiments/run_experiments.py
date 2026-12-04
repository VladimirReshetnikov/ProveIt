"""Runs the operation-count experiments of the paper and writes three CSVs.

    python3 experiments/run_experiments.py experiments/results

About eight minutes of CPython.  Every run checks, on every step, that the
structure under test reports the exact number of live values.
"""

import csv
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from workloads import bulk_jump, ratio_sweep, steady_state  # noqa: E402


def dump(path, rows):
    with open(path, "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)
    print("wrote", path, len(rows), "rows")


def main(out):
    os.makedirs(out, exist_ok=True)
    t0 = time.time()
    rows = []
    for kind in ("fifo", "jitter", "uniform", "loguniform"):
        for structure in ("hourglass", "slot_tree", "radix", "two_stacks"):
            if structure == "two_stacks" and kind != "fifo":
                continue
            for e in range(4, 19):
                rows.append(steady_state(structure, kind, 1 << e))
        print(kind, "done after", round(time.time() - t0), "s", flush=True)
    dump(os.path.join(out, "steady_state.csv"), rows)

    rows = [ratio_sweep(structure, log_rho)
            for structure in ("hourglass", "slot_tree", "radix")
            for log_rho in range(0, 41, 2)]
    dump(os.path.join(out, "ratio_sweep.csv"), rows)

    rows = [bulk_jump(structure, kind, 1 << 16, delta)
            for kind in ("uniform", "loguniform")
            for delta in (1, 16, 256, 4096, 65536)
            for structure in ("hourglass", "slot_tree")]
    dump(os.path.join(out, "bulk_jump.csv"), rows)


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "experiments/results")
