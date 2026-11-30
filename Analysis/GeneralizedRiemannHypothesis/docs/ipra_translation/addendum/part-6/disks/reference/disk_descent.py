"""Exact finite descent from a nonzero boundary index to a small sample.

The optional entry for the repository's original code requires its two
unmodified reference modules (see argparse --help). Run without arguments for
the standalone regression suite. All data entering a decision are rational.
"""
import argparse
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys


def rotate(z, turns):
    x, y = z
    return ((x, y), (-y, x), (-x, -y), (y, -x))[turns % 4]


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def scale(z, t):
    return z[0] * t, z[1] * t


def mul(z, w):
    return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


def ceiling(x):
    return -((-x.numerator) // x.denominator)


def mesh_size(lip, eps):
    n = max(1, ceiling(32 * lip / eps))
    return 1 << (n - 1).bit_length()


def disk_point(turn, i, j, n):
    u = Q(i, n)
    t = Q(j, n)
    den = 1 + t * t
    return rotate((u * (1 - t * t) / den, u * 2 * t / den), turn)


def edge(p, q):
    return int(p[0] > 0 and q[0] > 0) * (int(q[1] > 0) - int(p[1] > 0))


def perimeter(a, b, size):
    for t in range(size):
        yield a + t, b
    for t in range(size):
        yield a + size, b + t
    for t in range(size):
        yield a + size - t, b + size
    for t in range(size):
        yield a, b + size - t


def extract(sample, lip, eps):
    """sample(w, eta) has Euclidean error at most eta for f(w).
    lip bounds the Euclidean Lipschitz constant on the unit disk.
    Returns (w, fresh_sample_count, initial_index_or_None, dyadic_side).
    If the small-boundary exit is unused, the sampled outer loop must have
    nonzero index. The literal bad_disk hypotheses guarantee that condition.
    """
    eps, lip = Q(eps), Q(lip)
    if not 0 < eps <= 1 or lip < 0:
        raise ValueError("requires positive tolerance <=1 and nonnegative Lipschitz bound")
    eta = eps / 16
    n = mesh_size(lip, eps)
    cache_size = 0

    @cache
    def label(w):
        nonlocal cache_size
        cache_size += 1
        return sample(w, eta)

    @cache
    def cell_label(turn, i, j):
        return label(disk_point(turn, i, j, n))

    def index(turn, a, b, size):
        labels = (cell_label(turn, i, j) for i, j in perimeter(a, b, size))
        first = previous = next(labels)
        total = 0
        for current in labels:
            total += edge(previous, current)
            previous = current
        return total + edge(previous, first)

    for turn in range(4):
        for j in range(n):
            w = disk_point(turn, n, j, n)
            if max(map(abs, label(w))) <= eps / 2:
                return w, cache_size, None, n
    sectors = [index(turn, 0, 0, n) for turn in range(4)]
    initial = sum(sectors)
    if initial == 0:
        raise ValueError("zero outer index and no small boundary sample")
    turn = next(i for i in range(4) if sectors[i] != 0)
    a = b = 0
    size = n
    while size > 1:
        size //= 2
        children = [(a, b), (a + size, b),
                    (a + size, b + size), (a, b + size)]
        a, b = next((i, j) for i, j in children if index(turn, i, j, size) != 0)

    w = disk_point(turn, a, b, n)
    if max(map(abs, label(w))) > 3 * lip / n + 2 * eta:
        raise ValueError("the supplied evaluator or Lipschitz contract failed")
    assert cache_size <= 12 * n + 1
    return w, cache_size, initial, n


def witness_for_code(code, eps, reference_dir):
    """Apply only after the original bad_disk Boolean accepts."""
    sys.path.insert(0, str(Path(reference_dir).resolve()))
    import disk_certificate as dc
    import attachment_evaluator as ev
    if not dc.bad_disk(code):
        return None
    d = dc.decode(code)
    eps = Q(eps)
    if not 0 < eps <= 1:
        raise ValueError("requires positive tolerance <=1")
    eta = eps / 16
    q = d.modulus
    M = max(ev.m_bound(add(d.center, (x*d.radius, y*d.radius)))
            for x in (-1, 1) for y in (-1, 1))
    cutoff = q * ceiling(8 * q * M * M / eta)**2
    bits = ceiling(2 / eta).bit_length()

    def sample(w, tolerance):
        z = add(d.center, scale(w, d.radius))
        value, error = ev.evaluate(q, d.character, z, cutoff, Q(1, 2**bits))
        if error > tolerance:
            raise ValueError("original evaluator returned excess error")
        return value

    D = dc.box_derivative_bound(q, d.center, d.radius)
    w, calls, index, n = extract(sample, d.radius * D, eps)
    return add(d.center, scale(w, d.radius)), calls, index, n


def self_test():
    eps = Q(1, 4)
    # Non-real displacement; no root coincides with the rational mesh.
    b = (Q(-2, 13), Q(1, 7))
    for power in (1, 2, 3):
        def exact(w):
            base = add(w, b)
            acc = (Q(1), Q(0))
            for _ in range(power):
                acc = mul(acc, base)
            return acc

        # Fixed reproducible perturbation inside the Euclidean error budget.
        def sample(w, eta):
            return add(exact(w), (eta / 4, -eta / 4))

        lip = power * (1 + sum(map(abs, b)))**(power - 1)
        w, count, index, n = extract(sample, lip, eps)
        assert index == power and count <= 12*n+1
        assert sum(t*t for t in exact(w)) < eps**2
        print(f"displaced zero of order {power}: initial={index}, T={n}, samples={count}")

    w, _, index, _ = extract(lambda z, _: add(z, (-1, 0)), 1, eps)
    assert w == (1, 0) and index is None
    for f in (lambda w, eta: (1, 0), lambda w, eta: (0, -1)):
        try:
            extract(f, 0, eps)
        except ValueError as err:
            assert "zero outer index" in str(err)
        else:
            raise AssertionError("zero-index case accepted")
    # Signed orientation, exact center root, and degeneracies on internal cuts.
    w, _, index, _ = extract(lambda w, eta: (w[0], -w[1]), 1, eps)
    assert index == -1 and w[0]**2+w[1]**2 <= eps**2
    print("boundary exit, zero index, reversed orientation, degenerate internal cuts: PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference-dir", help="directory containing disk_certificate.py and attachment_evaluator.py")
    parser.add_argument("--code", type=int, help="natural-number code for the original bad_disk checker")
    parser.add_argument("--eps", type=Q, default=Q(1, 4))
    args = parser.parse_args()
    if args.reference_dir and args.code is not None:
        print(witness_for_code(args.code, args.eps, args.reference_dir))
    elif args.reference_dir or args.code is not None:
        parser.error("--reference-dir and --code must be given together")
    else:
        self_test()
