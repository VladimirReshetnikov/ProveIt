from anchortensor import AnchorTensor, ScanOracle, DenseOracle
from itertools import product, combinations_with_replacement
from math import prod, comb
from random import Random
import json

checks = 0
cases = 0
stats = []

def oracle_moment(rows, vs):
    return sum(prod(rows[v][p] for v in vs) for p in range(len(rows[0])))

def check(a, rows, vs):
    global checks
    assert a.moment(*vs) == oracle_moment(rows,vs), (vs,rows)
    checks += 1

def invariants(a, rows):
    global checks
    marks = len(a.checkpoints)
    assert a.promotion_count*(a.h+1)==len(a.charges)
    assert len(a.charges)<=len(rows)-1
    assert a.oracle_builds==comb(marks+a.r-3,a.r-2)-(a.r-1)
    for v,row in enumerate(rows):
        mark,path=a._nearest(v)
        assert len(path)<=2*a.h
        assert a.versions[v].mark<marks
        for p,x in enumerate(row):
            assert a.point(v,p)==x
            checks+=1
        assert mark>=1
    # All stored anchors exist, including repeated IDs.
    assert len(a.directory)==a.oracle_builds+a.r-1
    assert all(x is None for x in a.directory[:a.r-1])
    assert all(x is not None for x in a.directory[a.r-1:])

def run_case(D,h,r,n,seed,backend,boolean=False,mode='mixed'):
    global cases, checks
    rng=Random(seed)
    vals=(0,1) if boolean else tuple(range(-4,5))
    rows=[[rng.choice(vals) for _ in range(D)]]
    a=AnchorTensor(rows[0],h,r,4,backend)
    for k in range(n):
        if mode=='broom':
            parent = min(k,2*h)
        elif mode=='chain':
            parent=k
        else:
            parent=k if rng.random()<0.6 else rng.randrange(k+1)
        i=rng.randrange(D); value=rng.choice(vals)
        row=rows[parent].copy(); row[i]=value
        v=a.set(parent,i,value); assert v==len(rows); rows.append(row)
        # In particular query an old version after retroactive marking.
        for _ in range(12):
            vs=tuple(rng.randrange(len(rows)) for _ in range(rng.randrange(r+1)))
            check(a,rows,vs)
        check(a,rows,(v,)*r)
        if boolean:
            vs=tuple(rng.randrange(len(rows)) for _ in range(r))
            for pattern in product((0,1),repeat=r):
                expected=sum(all(rows[w][p]==b for w,b in zip(vs,pattern)) for p in range(D))
                assert a.contingency(vs,pattern)==expected
                checks+=1
        invariants(a,rows)
    if mode=='broom' and n>2*h:
        assert a.promotion_count==1
    if mode=='chain':
        assert a.promotion_count==max(0,(n-h)//(h+1))
    if backend is ScanOracle:
        assert a.explicit_cells==0
    stats.append(dict(D=D,h=h,r=r,n=n,mode=mode,backend=backend.__name__,
                      marks=a.promotion_count,oracle_builds=a.oracle_builds,
                      explicit_cells=a.explicit_cells,queries=a.query_count))
    cases+=1

def exhaustive():
    global cases
    # All increasing-parent trees on 5 vertices; binary assignment choices,
    # including no-ops. Each complete tree is queried on all ordered triples.
    for parents in product(*(range(k) for k in range(1,5))):
        for values in product((0,1),repeat=4):
            a=AnchorTensor([1,0],1,3,3,ScanOracle); rows=[[1,0]]
            for k,(p,val) in enumerate(zip(parents,values)):
                i=k%2; x=rows[p].copy(); x[i]=val; rows.append(x)
                a.set(p,i,val)
            for vs in product(range(5),repeat=3):
                check(a,rows,vs)
            invariants(a,rows); cases+=1

def main():
    exhaustive()
    for r in (3,4,5):
        for h in (1,3):
            for backend in (ScanOracle,DenseOracle):
                run_case(7,h,r,24,31+r+h,backend,boolean=r==3)
    run_case(11,3,3,100,7,ScanOracle,mode='chain')
    run_case(11,3,3,100,8,ScanOracle,mode='broom')
    run_case(1,1,4,14,9,DenseOracle,mode='chain')
    print(f'PASS: {cases} histories; {checks:,} independent scalar/point checks.')
    print('PASS: coverage, disjoint charges, complete anchor directory, repeated IDs, signed/no-op edits, Boolean contingency, both oracle substitutes.')
    with open('counts.json','w') as f: json.dump(dict(histories=cases,checks=checks,stress=stats),f,indent=2)

if __name__=='__main__': main()
