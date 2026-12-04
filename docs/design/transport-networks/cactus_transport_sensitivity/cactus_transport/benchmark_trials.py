"""Repeat seeded benchmarks and report the median of each independent run's median."""
import csv
import os
from pathlib import Path
import statistics
import subprocess
import sys


def main():
    dest = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("measurements")
    runs = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    if runs < 1:
        raise ValueError("positive run count required")
    dest.mkdir(exist_ok=True, parents=True)
    grouped = {}
    times = ("build_s", "index_us", "dense_python_us", "dense_numpy_us")
    for i in range(runs):
        runfile = dest / f"trial-{i+1}.csv"
        with runfile.open("w") as stream:
            subprocess.run([sys.executable, "-m", "cactus_transport.benchmark"], stdout=stream,
                           env={**os.environ,"OPENBLAS_NUM_THREADS":"1"}, check=True)
        with runfile.open(newline="") as stream:
            for row in csv.DictReader(stream):
                key = (row["family"], row["n"], row["k"])
                grouped.setdefault(key, []).append(row)
    out = []
    for rows in grouped.values():
        if len(rows) != runs or len({r["checksum"] for r in rows}) != 1:
            raise AssertionError("runs disagree")
        summary = dict(rows[0])
        for field in times:
            values = [float(r[field]) for r in rows if r[field]]
            summary[field] = (f"{statistics.median(values):.6f}" if values else "")
        summary["trials"] = runs
        out.append(summary)
    with (dest / "benchmark.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream,fieldnames=list(out[0]))
        writer.writeheader()
        writer.writerows(out)


if __name__ == "__main__":
    main()
