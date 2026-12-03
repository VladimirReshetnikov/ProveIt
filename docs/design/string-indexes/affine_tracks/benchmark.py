"""Reproducible scalar subtrack benchmark. Times depend on the Python host."""
import platform
import statistics
import time
from random import Random
from affine_rope import AffineRope
from static_index import FrozenTracks


def scan(x, i, y, j, length, p):
    """Fit an unknown 1D affinity at the first two distinct x-values, then verify."""
    x0, y0 = x[i], y[j]
    h = 1
    while h < length and x[i+h] == x0:
        if y[j+h] != y0:
            return h
        h += 1
    if h == length or y[j+h] == y0:
        return h
    scale = (y[j+h]-y0) * pow((x[i+h]-x0) % p, -1, p) % p
    bias = (y0-scale*x0) % p
    for t in range(h+1, length):
        if (scale*x[i+t]+bias) % p != y[j+t]:
            return t
    return length


def timed(call, jobs, length):
    samples = []
    for _ in range(7):
        start = time.perf_counter_ns()
        total = sum(call(i, length) for i in jobs)
        elapsed = time.perf_counter_ns() - start
        assert total == len(jobs) * length
        samples.append(elapsed / (1000 * len(jobs)))
    return statistics.median(samples)


def main():
    rng = Random(11905)
    n, p, padding = 16384, 1009, 19
    x = rng.choices(range(p), k=n)
    y = rng.choices(range(p), k=padding) + [(17*v+41) % p for v in x]
    start = time.perf_counter()
    idx = FrozenTracks(AffineRope(((v,) for v in seq), d=1, p=p).tokens()
                       for seq in (x, y))
    print("Python", platform.python_version(), platform.machine())
    print(f"Two-track index build including tokenization: {time.perf_counter()-start:.3f} s")
    print("Length    scan (us/query)    frozen (us/query)")
    for length in (128, 1024, 8192):
        jobs = [rng.randrange(n-length+1) for _ in range(256)]
        linear = timed(lambda i,m: scan(x,i,y,padding+i,m,p), jobs, length)
        indexed = timed(lambda i,m: idx.affine_lce(0,i,1,padding+i,m), jobs, length)
        print(f"{length:6d}    {linear:15.2f}    {indexed:17.2f}")


if __name__ == "__main__":
    main()
