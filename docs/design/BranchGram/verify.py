#!/usr/bin/env python3
"""Reproducible, deterministic model-based checks. No performance benchmarks."""
import random
from branchgram import BranchGram, dot


def randomized(seed,d,k,b,steps=500):
    rng=random.Random(seed)
    g=BranchGram(d,k,b)
    oracle=[[0]*d]
    checked=0
    while len(oracle)-1 < steps:
        length=min(rng.choice([1,1,1,2,7,19,37]),steps-len(oracle)+1)
        batch=[]
        for _ in range(length):
            parent=rng.choice([len(oracle)-1,len(oracle)-1,rng.randrange(len(oracle))])
            i=rng.randrange(d)
            val=rng.choice([0,0,rng.randrange(-10,11),oracle[parent][i]])
            child=oracle[parent].copy();child[i]=val
            batch.append((parent,i,val));oracle.append(child)
        g.batch(batch)
        g.validate()
        for _ in range(35):
            u,v=rng.randrange(len(oracle)),rng.randrange(len(oracle))
            assert g.inner(u,v)==dot(oracle[u],oracle[v])
            assert g.squared_distance(u,v)==sum((x-y)**2 for x,y in zip(oracle[u],oracle[v]))
            assert g.vector(u)==oracle[u]
            checked+=1
    g.validate(exhaustive=True)
    return checked,g.stats['promotions'],g.stats['seals']


def adversarial():
    # Repeatedly branch from the same boundary vertex. A naive mark-at-leaf
    # rule marks each fork; midpoint promotion reuses the shared prefix.
    k=5;g=BranchGram(13,k,3);v=0
    for j in range(2*k):v=g.fork(v,j%13,j+1)
    pivot=v
    for j in range(1000):g.fork(pivot,j%13,j-500)
    assert len(g.anchors)-1==1
    g.validate(exhaustive=True)
    # Linear batch fills whole slabs, with no pending row materialization.
    k=3;b=7;g=BranchGram(11,k,b)
    # First promotion at 2k+1, subsequent promotions every k+1 on a path.
    steps=2*k+1+(b-1)*(k+1)
    g.batch([(j,j%11,(j+1)*(-1 if j%2 else 1)) for j in range(steps)])
    assert g.sealed==b and g.stats['pending_entries']==0
    g.validate(exhaustive=True)
    for u in range(len(g.versions)):
        for v in range(len(g.versions)):
            assert g.inner(u,v)==dot(g.vector(u),g.vector(v))
    # A second batch adds exactly one full slab (and cross-slab oracle).
    start=len(g.versions)-1
    g.batch([(j,j%11,2*j-40) for j in range(start,start+b*(k+1))])
    assert g.sealed==2*b and g.stats['pending_entries']==0
    g.validate(exhaustive=True)
    for u in range(len(g.versions)):
        for v in range(len(g.versions)):
            assert g.inner(u,v)==dot(g.vector(u),g.vector(v))
    # Mixed mode: pending rows are discarded after a direct slab build.
    g.fork(len(g.versions)-1,0,17)
    start=len(g.versions)-1
    g.batch([(j,j%11,j) for j in range(start,start+2*(k+1))])
    assert g.pending_rows
    g.validate(exhaustive=True)
    start=len(g.versions)-1
    g.batch([(j,j%11,-j) for j in range(start,start+b*(k+1))])
    g.validate(exhaustive=True)
    # All-zero vector, no-op edits, one-dimensional vectors.
    z=BranchGram(1,1,1)
    z.batch([(j,0,0) for j in range(30)])
    z.validate(exhaustive=True)
    assert z.inner(0,30)==z.inner(30,30)==0
    print('Adversarial persistent replay, direct full-slab batch, cross-slab, mixed pending/sealed, zero cases: PASS')


if __name__=='__main__':
    adversarial()
    total=marks=seals=0
    for seed in range(24):
        d=[1,2,7,17,31,64][seed%6]
        k=[1,2,5,7][seed%4]
        b=[1,3,8,11][seed%4]
        a,c,e=randomized(seed,d,k,b)
        total+=a;marks+=c;seals+=e
    print(f'24 randomized runs, 12000 updates, {total} independently checked version-pair queries (plus distance), {marks} promotions, {seals} seals: PASS')
    print('AVL Euler sequence checked against independent parent walks and balance/aggregate invariants.\nNote: DenseSlab is a semantic substitute, not the accelerated oracle.')
