"""Deterministic differential tests and counting probes; no performance claims."""
from dataclasses import asdict
from itertools import product
import json
import random
from landmark_gram import LandmarkGram, DenseOracle, ScanOracle, dot


def check(ds, truth, u, v):
    a,b=truth[u],truth[v]
    assert ds.inner(u,v)==dot(a,b)
    assert ds.distance2(u,v)==sum((x-y)**2 for x,y in zip(a,b))
    assert ds.norm2(u)==dot(a,a)
    return 2


def workload(kind, h, k, factory, seed):
    rng=random.Random(seed); d=17; count=180 if factory is DenseOracle else 1200
    truth=[tuple(rng.randint(-20,20) for _ in range(d))]
    ds=LandmarkGram(truth[0],count+1,h,k,factory)
    checked=0
    for t in range(1,count+1):
        if kind=='chain': p=t-1
        elif kind=='star': p=0
        elif kind=='comb': p=t-1 if t%3 else max(0,t-2)
        elif kind=='bursts': p=max(0,t-1 if t%41 else t-35)
        else: p=rng.randrange(t)
        i=rng.randrange(d) if t%5 else 0
        x=truth[p][i] if t%7==0 else rng.randint(-10000,10000)
        a=list(truth[p]); a[i]=x; truth.append(tuple(a))
        assert ds.set(p,i,x)==t
        assert ds.get(p,i)==truth[p][i]
        assert ds.get(t,i)==x
        for _ in range(5):
            u,v=rng.randrange(t+1),rng.randrange(t+1)
            checked+=check(ds,truth,u,v)
        if t%103==0: ds.audit()
    ds.audit()
    for _ in range(500): checked+=check(ds,truth,rng.randrange(count+1),rng.randrange(count+1))
    assert ds.counts.promotions<=count//h
    assert ds.counts.rebuilds==ds.counts.promotions//k
    assert ds.counts.max_residual<2*h
    assert ds.counts.marking_steps<=2*h*count
    L=1+count//h
    assert ds.counts.max_pending_cells<=L*(k+1)
    return checked,asdict(ds.counts)


def exhaustive():
    # Exhaust every rooted increasing tree with 6 non-root vertices, three h's.
    # Values force both cancellation and repeated-coordinate writes.
    trees=queries=0
    for parents in product(*(range(i) for i in range(1,7))):
        trees+=1
        for h in (1,2,3):
            ds=LandmarkGram([3,-2,5],7,h,2,ScanOracle)
            truth=[(3,-2,5)]
            for j,p in enumerate(parents,1):
                a=list(truth[p]); i=j%3; x=(-1)**j*j
                a[i]=x; truth.append(tuple(a)); ds.set(p,i,x)
            ds.audit()
            for i in range(7):
                for j in range(i,7):
                    assert ds.inner(i,j)==dot(truth[i],truth[j]); queries+=1
    return trees,queries


def batches():
    rng=random.Random(20261203); d=9; cap=601
    ds=LandmarkGram([0]*d,cap,3,4,ScanOracle)
    truth=[(0,)*d]; checked=0
    for t in range(12):
        updates=[]
        for j in range(50):
            n=len(truth); p=n-1 if j%4 else rng.randrange(n)
            i=rng.randrange(d); x=rng.randint(-15,15)
            a=list(truth[p]); a[i]=x; truth.append(tuple(a)); updates.append((p,i,x))
        if t%2:
            ds.append_batch(updates)
        else:
            for p,i,x in updates: ds.set(p,i,x)
        ds.audit()
        for _ in range(100): checked+=check(ds,truth,rng.randrange(len(truth)),rng.randrange(len(truth)))
    try: ds.set(0,0,1)
    except OverflowError: pass
    else: raise AssertionError('capacity')
    return checked,asdict(ds.counts)


if __name__=='__main__':
    results={}; total=0
    for kind in ('chain','star','comb','bursts','random'):
        for h,k in ((1,5),(3,7),(11,4)):
            for factory in (DenseOracle,ScanOracle):
                checked,c=workload(kind,h,k,factory,312+17*h)
                total+=checked; results[f'{kind}/{h}/{k}/{factory.__name__}']=c
    trees,queries=exhaustive(); total+=queries
    checked,c=batches(); total+=checked; results['mixed_batches']=c
    print(f'PASS: {total:,} exact scalar comparisons (inner products and squared distances).')
    print(f'Exhaustive increasing trees: {trees:,}, three landmark spacings each, {queries:,} pair checks.')
    print('PASS: disjoint charge sets, residual distances, bridge cell limits, old-version reads,')
    print('      exact signed arithmetic, no-op writes, repeated coordinates, freeze counts, batch append.')
    print('Backend: exact DenseOracle and ScanOracle stand-ins, not AF-F14.')
    print('The following are counting probes, not timing benchmarks.')
    print(json.dumps({k:results[k] for k in ('chain/3/7/DenseOracle','star/3/7/DenseOracle','random/3/7/ScanOracle','mixed_batches')},indent=2))
    with open('counts.json','w') as f: json.dump(results,f,indent=2,sort_keys=True)
