"""Reproducible semantic checks; the frozen table is deliberately naive."""
from random import Random
from reference import PPMI


def brute_select(values, r):
    for i,v in enumerate(values):
        r -= v
        if r <= 0:
            return i
    raise AssertionError('bad rank')


def exercise(seed, d, binary):
    rng = Random(seed)
    idx = PPMI(d, 350, h=3, freeze_every=4, binary=binary)
    snapshots = [[0]*d]
    records = []
    checks = 0
    for step in range(260):
        # Long chain, then repeated forks from old internal nodes, then mixed.
        if step < 90:
            par = len(snapshots)-1
        elif step < 150:
            par = 23 + (step % 7)
        else:
            par = rng.randrange(len(snapshots))
        pos = rng.randrange(d)
        val = rng.randrange(2 if binary else 12)
        if step % 13 == 0:
            val = snapshots[par][pos]
        nxt = snapshots[par].copy()
        nxt[pos] = val
        ident = idx.set(par, pos, val)
        snapshots.append(nxt)
        records.append((par,pos,val))
        assert ident == len(snapshots)-1
        for _ in range(5):
            u,v = rng.randrange(len(snapshots)),rng.randrange(len(snapshots))
            size = 1 << rng.randrange(d.bit_length())
            su,sv = rng.randrange(d//size)*size,rng.randrange(d//size)*size
            mask = rng.randrange(16) if binary and rng.randrange(2) else None
            opts = dict(start_u=su,start_v=sv,size=size,mask=mask)
            x,y = snapshots[u][su:su+size],snapshots[v][sv:sv+size]
            weights = [a*b if mask is None else (mask >> (2*a+b))&1 for a,b in zip(x,y)]
            t = rng.randrange(size+1)
            lo,hi = sorted((rng.randrange(size+1),rng.randrange(size+1)))
            assert idx.get(u, su) == x[0]
            assert idx.total(u,v,**opts) == sum(weights)
            assert idx.prefix(u,v,t,**opts) == sum(weights[:t])
            assert idx.range_mass(u,v,lo,hi,**opts) == sum(weights[lo:hi])
            assert idx.report(u,v,**opts) == [i for i,w in enumerate(weights) if w]
            assert idx.next_nonzero(u,v,t,**opts) == next((i for i in range(t,size) if weights[i]),None)
            if sum(weights):
                rank = rng.randint(1,sum(weights))
                assert idx.select(u,v,rank,**opts) == brute_select(weights,rank)
                checks += 1
            else:
                try:
                    idx.select(u,v,1,**opts)
                    raise AssertionError('bad rank accepted')
                except ValueError:
                    pass
            checks += 6
    idx.check()
    # Offline build with bridges omitted until initial freeze; then online append.
    bulk = PPMI.bulk_load(d,350,records[:120],h=3,freeze_every=4,binary=binary)
    for par,p,x in records[120:]:
        bulk.set(par,p,x)
    bulk.check()
    for u in range(0,len(snapshots),7):
        for v in range(0,len(snapshots),11):
            weights = [a*b for a,b in zip(snapshots[u],snapshots[v])]
            assert bulk.total(u,v) == sum(weights)
            assert bulk.report(u,v) == [i for i,w in enumerate(weights) if w]
            checks += 2
    assert sum(ar.freezes for ar in idx.arenas) > 0
    print(f'D={d:2}, binary={binary}, versions={len(snapshots)}, assertions={checks}, '
          f'promotions={sum(a.promotions for a in idx.arenas)}, '
          f'freezes={sum(a.freezes for a in idx.arenas)}, '
          f'overlay_copies={idx.overlay_copies}, scan_fallbacks={idx.scan_fallbacks}')
    return checks


def exhaustive_boolean():
    d=4
    idx=PPMI(d,100,h=2,freeze_every=2,binary=True)
    ids=[]
    for mask in range(16):
        v=0
        for i in range(d):
            if mask>>i&1:
                v=idx.set(v,i,1)
        ids.append(v)
    checks=0
    for i,u in enumerate(ids):
        for j,v in enumerate(ids):
            for mask in range(16):
                values=[(mask>>(2*((i>>k)&1)+((j>>k)&1)))&1 for k in range(d)]
                assert idx.report(u,v,mask=mask)==[k for k,a in enumerate(values) if a]
                assert idx.total(u,v,mask=mask)==sum(values)
                for t in range(d+1):
                    assert idx.prefix(u,v,t,mask=mask)==sum(values[:t])
                    checks+=1
                for r in range(1,sum(values)+1):
                    assert idx.select(u,v,r,mask=mask)==brute_select(values,r)
                    checks+=1
                checks+=2
    idx.check()
    print(f'Exhaustive D=4: 256 ordered set pairs x 16 truth tables; {checks} assertions')
    return checks


def concentrated_branches():
    # Every level sees a long chain of edits to one coordinate; even the
    # deepest arena must freeze. Subsequent forks target old unmarked nodes.
    d=16
    idx=PPMI(d,200,h=2,freeze_every=3)
    values=[0]
    v=0
    for i in range(48):
        x=(7*i+3)%17
        v=idx.set(v,11,x)
        values.append(x)
    for i in range(80):
        par=1+i%25
        x=(i*i+2)%19
        v=idx.set(par,11,x)
        values.append(x)
    for u in range(len(values)):
        for v in range(0,len(values),5):
            assert idx.total(u,v)==values[u]*values[v]
            assert idx.report(u,v)==([11] if values[u]*values[v] else [])
    idx.check()
    assert all(ar.freezes > 0 for ar in idx.arenas)
    c=len(values)*len(range(0,len(values),5))*2
    print(f'Concentrated branching: {len(values)} versions, {c} assertions, every level froze')
    return c


if __name__=='__main__':
    total=exhaustive_boolean()+concentrated_branches()
    for d in (8,16,32):
        for binary in (False,True):
            total+=exercise(20261203+d+binary,d,binary)
    print(f'PASS: {total} counted semantic assertions, plus internal invariant checks.')
    print('Frozen oracle = explicit triangular table; no measured AF-F14 performance claim.')
