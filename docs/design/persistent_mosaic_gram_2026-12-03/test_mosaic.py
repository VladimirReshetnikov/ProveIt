"""Deterministic randomized differential tests and targeted operation probes."""
import itertools
import random
from mosaic import MosaicGram, ExplicitGrid, ScanningGrid, Work


def randomized():
    checks=0
    rng=random.Random(20261203)
    for backend in (ExplicitGrid,ScanningGrid):
        for p in (2,8,101,1024):
            for d in (1,3,8,17,31):
                rows=[[rng.randrange(-100,100) for _ in range(d)] for _ in range(5)]
                for spacing in sorted({1,min(4,d),d}):
                    m=MosaicGram(rows,p,spacing,backend,oracle_cost=2)
                    versions=[(m.base(i),tuple(a%p for a in row)) for i,row in enumerate(rows)]
                    for _ in range(120):
                        x,a=rng.choice(versions); y,b=rng.choice(versions)
                        l,r=sorted([rng.randrange(d+1),rng.randrange(d+1)])
                        i=rng.randrange(len(rows)); c,e=rng.randrange(-50,50),rng.randrange(-50,50)
                        mode=rng.randrange(5)
                        if mode==0:
                            z=m.paint(x,l,r,i,c,e); ref=a[:l]+tuple((c*t+e)%p for t in rows[i][l:r])+a[r:]
                        elif mode==1:
                            z=m.affine(x,l,r,c,e); ref=a[:l]+tuple((c*t+e)%p for t in a[l:r])+a[r:]
                        elif mode==2:
                            z=m.copy(x,y,l,r); ref=a[:l]+b[l:r]+a[r:]
                        elif mode==3:
                            k=rng.randrange(d); z=m.set(x,k,e); ref=a[:k]+(e%p,)+a[k+1:]
                        else:
                            z=m.affine(x,0,d,c,e); ref=tuple((c*t+e)%p for t in a)
                        versions.append((z,ref))
                        assert tuple(m.get(z,k) for k in range(d)) == ref
                        assert tuple(m.get(x,k) for k in range(d)) == a
                        assert tuple(m.get(y,k) for k in range(d)) == b
                        checks+=3
                        u,ar=rng.choice(versions); v,br=rng.choice(versions)
                        q,s=sorted([rng.randrange(d+1),rng.randrange(d+1)])
                        expect=sum(t*w for t,w in zip(ar[q:s],br[q:s]))%p
                        assert m.dot(u,v,q,s)==expect
                        assert m.dot(u,v,q,s,sparse=True)==expect
                        assert m.moments(u,q,s)==(sum(ar[q:s])%p,sum(t*t for t in ar[q:s])%p)
                        checks+=3
    return checks


def exhaustive():
    rows=list(itertools.product(range(2),repeat=4)); p=2
    m=MosaicGram(rows,p,2)
    states=[(m.base(i),row) for i,row in enumerate(rows)]
    # All one-point edits of all binary length-four base rows.
    for v,row in states[:]:
        for k in range(4):
            for a in range(2):
                states.append((m.set(v,k,a),row[:k]+(a,)+row[k+1:]))
    checks=0
    for (x,a),(y,b) in itertools.product(states,repeat=2):
        for l in range(5):
            for r in range(l,5):
                expected=sum(u*v for u,v in zip(a[l:r],b[l:r]))%2
                assert m.dot(x,y,l,r)==expected
                assert m.dot(x,y,l,r,sparse=True)==expected
                checks+=2
    return checks


def probes():
    rng=random.Random(50)
    print('Sparse-anchor probe (explicit-table backend; counts exclude backend internals):')
    print('D, distinct edited positions, visits, oracle calls, scanned coordinates')
    for d in (64,256,1024,4096,16384):
        p=65536
        rows=[[rng.randrange(p) for _ in range(d)] for _ in range(2)]
        m=MosaicGram(rows,p,d,oracle_cost=2)
        x,y=m.base(0),m.base(1)
        pos=[1,d//2,d-2]
        for k in pos:
            x=m.set(x,k,17); y=m.set(y,k,23)
        w=Work(); got=m.dot(x,y,sparse=True,work=w)
        expect=sum(m.get(x,k)*m.get(y,k) for k in range(d))%p
        assert got==expect
        assert w.oracle_calls==1 and w.scanned_coordinates<=2*len(pos)
        assert w.visits<=4*len(pos)*d.bit_length()+1
        print(f'{d}, {len(pos)}, {w.visits}, {w.oracle_calls}, {w.scanned_coordinates}')
        # Shared, non-uniform core under two different full-range affine maps.
        a=m.affine(x,0,d,2,1); b=m.affine(x,0,d,3,4)
        w=Work(); got=m.dot(a,b,work=w)
        assert got==sum(m.get(a,k)*m.get(b,k) for k in range(d))%p
        assert w.shared_core_stops==1 and w.visits==1
    # Nonuniform source range copy, both source and destination carry affine tags.
    m=MosaicGram([[0,1,2,3,4,5,6],[8,7,6,5,4,3,2]],8,3)
    a=m.affine(m.paint(m.base(0),1,5,1),0,7,3,5)
    b=m.affine(m.paint(m.base(1),3,6,0),0,7,2,3)
    c=m.copy(a,b,2,6)
    assert [m.get(c,k) for k in range(7)]==[m.get(b if 2<=k<6 else a,k) for k in range(7)]
    print('Shared-core and tagged-copy probes passed.')


if __name__=='__main__':
    print('Randomized differential assertions:',randomized())
    print('Exhaustive binary length-four query assertions:',exhaustive())
    probes()
    print('ALL TESTS PASSED')
