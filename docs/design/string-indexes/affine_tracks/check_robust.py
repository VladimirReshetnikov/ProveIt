"""Compare the basis-peeling verifier with the entire finite affine group."""
from itertools import product
from random import Random

from affine_rope import AffineRope
from robust import matching_except_by_bases
from verify import affine_group


def check(a, b, maps, x, y):
    optimum = min(sum(f[u] != v for u,v in zip(a,b)) for f in maps)
    for k in sorted({max(0,optimum-1), optimum, len(a)}):
        ans = matching_except_by_bases(x, y, k)
        assert (ans is not None) == (optimum <= k)
        if ans is not None:
            assert list(ans) == sorted(set(ans))
            assert len(ans) <= k and all(0 <= i < len(a) for i in ans)
            assert any(all(i in ans or f[u] == v for i,(u,v) in enumerate(zip(a,b)))
                       for f in maps)


def all_small():
    total = 0
    for d,p,bound in ((2,2,3), (1,3,3)):
        states = tuple(product(range(p), repeat=d))
        maps = affine_group(d,p)
        for n in range(bound+1):
            words = [(s,AffineRope(s,d=d,p=p)) for s in product(states,repeat=n)]
            for (a,x), (b,y) in product(words,repeat=2):
                check(a,b,maps,x,y)
                total += 1
    return total


def planted():
    d,p = 2,3
    maps = affine_group(d,p)
    pts = tuple(product(range(p),repeat=d))
    rng = Random(20261204)
    total = 0
    for n in range(5,14):
        for k in range(4):
            a = tuple(rng.choices(pts,k=n))
            f = rng.choice(maps)
            b = [f[u] for u in a]
            for i in rng.sample(range(n), k):
                b[i] = rng.choice(pts)
            check(a,b,maps,AffineRope(a,d=d,p=p),AffineRope(b,d=d,p=p))
            total += 1
    # Only the good pairs span a line; the extra source dimension has a
    # contradictory observed image. Also include constant inlier tracks.
    a = ((0,0), (0,1), (0,2), (1,0), (2,0))*2
    b = ((0,0), (0,1), (0,2), (0,0), (0,0))*2
    check(a,b,maps,AffineRope(a,d=d,p=p),AffineRope(b,d=d,p=p))
    a, b = ((1,1),)*8, ((1,0),)*7+((0,0),)
    check(a,b,maps,AffineRope(a,d=d,p=p),AffineRope(b,d=d,p=p))
    return total+2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("exhaustive aligned pairs:", all_small())
    print("planted and degenerate pairs:", planted())
    print("All basis-peeling checks passed.")
