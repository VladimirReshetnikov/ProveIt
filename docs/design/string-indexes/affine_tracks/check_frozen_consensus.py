"""Check robust frozen subtrack queries by trying every affine bijection."""
from itertools import product
from random import Random

from frozen_consensus import FrozenConsensus
from verify import affine_group


def check(index, maps, a, i, b, j, n):
    pairs = list(zip(index.points[a][i:i+n], index.points[b][j:j+n]))
    opt = min(sum(f[x] != y for x,y in pairs) for f in maps)
    for k in sorted({0, max(0,opt-1), opt, n}):
        out = index.matching_except(a,i,b,j,n,k)
        assert (out is not None) == (opt <= k)
        if out is not None:
            assert list(out) == sorted(set(out)) and len(out) <= k
            assert all(0 <= pos < n for pos in out)
            assert any(all(pos in out or f[x] == y for pos,(x,y) in enumerate(pairs))
                       for f in maps)


def run():
    exact = 0
    for d,p in ((2,2), (1,3)):
        pts = tuple(product(range(p),repeat=d))
        group = affine_group(d,p)
        for n in range(4):
            tracks = list(product(pts,repeat=n))
            index = FrozenConsensus(tracks,d=d,p=p)
            for a,b in product(range(len(tracks)),repeat=2):
                check(index,group,a,0,b,0,n)
                exact += 1
    r = Random(214)
    d,p = 2,3
    pts = tuple(product(range(p),repeat=d))
    group = affine_group(d,p)
    a = tuple(r.choices(pts,k=34))
    f = r.choice(group)
    b = [f[x] for x in a]
    for loc in (6,10,23):
        b[loc] = (0,0)
    tracks = (a, tuple(r.choices(pts,k=3))+tuple(b), tuple(r.choices(pts,k=22)))
    index = FrozenConsensus(tracks,d=d,p=p)
    arbitrary = 0
    for _ in range(150):
        x,y = r.choices(range(len(tracks)),k=2)
        n = r.randrange(min(len(tracks[x]),len(tracks[y]),10)+1)
        check(index,group,x,r.randrange(len(tracks[x])-n+1),
              y,r.randrange(len(tracks[y])-n+1),n)
        arbitrary += 1
    for i in range(18):
        check(index,group,0,i,1,3+i,16)
        arbitrary += 1
    return exact, arbitrary


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    exact, arbitrary = run()
    print("exhaustive aligned pairs:", exact)
    print("bounded substring pairs:", arbitrary)
    print("All frozen consensus checks passed.")
