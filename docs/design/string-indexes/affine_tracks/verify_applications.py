"""Exhaustive tests against permutation tables and all interval partitions."""

from itertools import combinations, product
from random import Random

from affine_rope import AffineRope
from applications import matching_except, minimum_pieces
from verify import affine_group


def brute_pieces(x, y, group):
    n = len(x)
    if not n:
        return 0
    for count in range(1, n+1):
        for internal in combinations(range(1,n), count-1):
            cuts = (0,) + internal + (n,)
            if all(any(all(f[x[j]] == y[j] for j in range(a,b)) for f in group)
                   for a, b in zip(cuts, cuts[1:])):
                return count
    raise AssertionError("all singleton pairs must match")


def check_pair(x, y, rx, ry, group):
    n = len(x)
    parts = minimum_pieces(rx, ry)
    assert len(parts) == brute_pieces(x, y, group)
    front = 0
    for a, b in parts:
        assert a == front < b <= n
        assert any(all(f[x[i]] == y[i] for i in range(a, b)) for f in group)
        front = b
    assert front == n
    mismatch = min(sum(f[u] != v for u, v in zip(x,y)) for f in group)
    for k in sorted({max(0,mismatch-1), mismatch, min(n,mismatch+1)}):
        out = matching_except(rx, ry, k)
        assert (out is None) == (k < mismatch)
        if out is not None:
            assert tuple(sorted(set(out))) == out
            assert len(out) <= k and all(0 <= i < n for i in out)
            assert any(all(i in out or f[u] == v for i,(u,v) in enumerate(zip(x,y)))
                       for f in group)


def exhaustive(d, p, max_len):
    alphabet = tuple(product(range(p), repeat=d))
    group = affine_group(d,p)
    total = 0
    for n in range(max_len+1):
        seqs = [(s,AffineRope(s,d=d,p=p)) for s in product(alphabet,repeat=n)]
        for a, ra in seqs:
            for b, rb in seqs:
                check_pair(a,b,ra,rb,group)
                total += 1
    return total


def randomized():
    rng = Random(4913)
    d, p = 2, 3
    pts = tuple(product(range(p), repeat=d))
    group = affine_group(d,p)
    for n in range(5,12):
        for it in range(11):
            a = tuple(rng.choices(pts, k=n))
            f = rng.choice(group)
            b = [f[u] for u in a]
            for j in rng.sample(range(n), it % 4):
                b[j] = rng.choice(pts)
            check_pair(a,b,AffineRope(a,d=d,p=p),AffineRope(b,d=d,p=p),group)
    return 77


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("exhaustive aligned pairs:", exhaustive(1,3,3) + exhaustive(2,2,3))
    print("longer planted and corrupted pairs:", randomized())
    print("All application checks passed.")
