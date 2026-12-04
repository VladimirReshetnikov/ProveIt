"""Time exact sensitivity queries against dense linear algorithms on two cacti.

Run at the archive root with "python -m cactus_transport.benchmark > benchmark.csv".
The core index and pure Python comparators need only the standard library.
Installing NumPy additionally times vectorized dense recomputation. Times are
medians across three fresh builds and 31 distinct, reproducible queries per
row. Neither input generation nor imports are timed. Warm-up precedes query
timing, and the order of the competing methods rotates between queries.
"""

import csv
import gc
import platform
import random
import sys
from itertools import accumulate
from statistics import median
from time import perf_counter_ns

try:
    import numpy as np
except ImportError:
    np = None

if __package__:
    from .transport import CactusTransport
else:
    from transport import CactusTransport


SEED = 20261203
SIZES = (1001, 10001, 30001)
SAMPLES = 31
BUILDS = 3


def select(values, k):
    """Deterministic linear-time median-of-medians selection."""
    while len(values) > 24:
        medians = []
        for i in range(0, len(values), 5):
            group = sorted(values[i:i + 5])
            medians.append(group[len(group) // 2])
        pivot = select(medians, len(medians) // 2)
        smaller = []
        larger = []
        for x in values:
            if x < pivot:
                smaller.append(x)
            elif x > pivot:
                larger.append(x)
        if k < len(smaller):
            values = smaller
        elif k < len(values) - len(larger):
            return pivot
        else:
            k -= len(values) - len(larger)
            values = larger
    return sorted(values)[k]


def dense_python(family, baseline, changes):
    b = baseline.copy()
    for u, d in changes.items():
        b[u] += d
    if family == "cycle":
        levels = list(accumulate(b))
        center = select(levels, len(levels) // 2)
        return sum(abs(x - center) for x in levels)
    # Each unit triangle with rooted vertices (i,i+1,i+2) has edge
    # levels 0, b[i+1], b[i+1]+suffix[i+2]. Its optimum is their range.
    tail = b[-1]
    cost = 0
    for i in range(len(b) - 3, -1, -2):
        mid = b[i + 1]
        tail += mid
        cost += max(0, mid, tail) - min(0, mid, tail)
        tail += b[i]
    return cost


def dense_numpy(family, baseline, changes):
    b = baseline.copy()
    for u, d in changes.items():
        b[u] += d
    if family == "cycle":
        levels = np.cumsum(b)
        k = len(levels) // 2
        center = np.partition(levels, k)[k]
        return int(np.abs(levels - center).sum())
    mid = b[1::2]
    tail = mid + np.cumsum(b[::-1])[::-1][2::2]
    maxima = np.maximum(np.maximum(mid, tail), 0)
    minima = np.minimum(np.minimum(mid, tail), 0)
    return int((maxima - minima).sum())


def make_data(family, n, rng):
    if family == "cycle":
        edges = [(u, (u + 1) % n, 1) for u in range(n)]
    else:
        edges = []
        for i in range(0, n - 1, 2):
            edges.extend(((i, i + 1, 1), (i + 1, i + 2, 1), (i + 2, i, 1)))
    # Differences of a bounded random sequence give balanced, dense changes
    # of sign and keep every aggregate within int64 in the NumPy comparison.
    levels = [rng.randint(-n, n) for _ in range(n)]
    b = [x - levels[i - 1] for i, x in enumerate(levels)]
    return edges, b


def make_query(k, n, rng):
    sites = rng.sample(range(n), k)
    deltas = {}
    for j in range(0, k, 2):
        amount = rng.randint(1, n)
        deltas[sites[j]], deltas[sites[j + 1]] = amount, -amount
    return deltas


def cpu_name():
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as source:
            return next(line.split(":", 1)[1].strip() for line in source if line.startswith("model name"))
    except (OSError, StopIteration):
        return platform.processor() or platform.machine()


def benchmark(family, n, seed):
    rng = random.Random(seed)
    edges, baseline = make_data(family, n, rng)
    build_times = []
    for attempt in range(BUILDS):
        if attempt:
            del index
        gc.collect()
        start = perf_counter_ns()
        index = CactusTransport(n, edges, baseline)
        build_times.append((perf_counter_ns() - start) / 1e9)
    array = np.asarray(baseline, dtype=np.int64) if np is not None else None
    methods = [
        ("index_us", index.query),
        ("dense_python_us", lambda q: dense_python(family, baseline, q)),
    ]
    if np is not None:
        methods.append(("dense_numpy_us", lambda q: dense_numpy(family, array, q)))

    for k in (2, 8):
        samples = [make_query(k, n, rng) for _ in range(SAMPLES + 1)]
        for _, f in methods:
            f(samples[0])
        times = {label: [] for label, _ in methods}
        checksum = 0
        for i, changes in enumerate(samples[1:]):
            answers = []
            for j in range(len(methods)):
                label, f = methods[(i + j) % len(methods)]
                start = perf_counter_ns()
                answer = f(changes)
                times[label].append((perf_counter_ns() - start) / 1000)
                answers.append(answer)
            if any(v != answers[0] for v in answers):
                raise AssertionError((family, n, k, changes, answers))
            checksum += answers[0]
        yield dict(family=family, n=n, edges=len(edges), k=k, samples=SAMPLES,
                   seed=seed, build_samples=BUILDS, build_s=f"{median(build_times):.6f}",
                   **{label: f"{median(v):.3f}" for label, v in times.items()},
                   checksum=checksum, cpu=cpu_name(), python=platform.python_version(),
                   numpy=np.__version__ if np is not None else "absent")


def main():
    fields = ("family", "n", "edges", "k", "samples", "seed", "build_samples",
              "build_s", "index_us", "dense_python_us", "dense_numpy_us", "checksum",
              "cpu", "python", "numpy")
    writer = csv.DictWriter(sys.stdout, fieldnames=fields, lineterminator="\n")
    writer.writeheader()
    for i, family in enumerate(("cycle", "triangle_chain")):
        for n in SIZES:
            for row in benchmark(family, n, SEED + 100000 * i + n):
                writer.writerow(row)
                sys.stdout.flush()


if __name__ == "__main__":
    main()
