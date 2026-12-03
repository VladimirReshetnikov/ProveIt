#!/usr/bin/env python3
"""Reproducible differential tests; no timing claims."""
from itertools import product
from collections import Counter
import random, json
from lagrange import GapIndex, RangeGapIndex, ScanOracle, DenseOracle, cdf_packed

R = random.Random(20261203)
checks = Counter()
activity = Counter()

def brute_hist(a,b):
    c=Counter()
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if x*y: c[j-i]+=x*y
    return c

def validate(index,rows,i,j):
    hist=brute_hist(rows[i],rows[j]); d=len(rows[0])
    for t in range(-d-1,d+1):
        assert index.cdf(i,j,t)==sum(v for k,v in hist.items() if k<=t)
        checks['cdf']+=1
    for _ in range(3):
        l,r=sorted((R.randrange(-d-2,d+2),R.randrange(-d-2,d+2)))
        assert index.count(i,j,l,r)==sum(v for k,v in hist.items() if l<=k<=r)
        assert index.histogram(i,j,l,r)==sorted((k,v) for k,v in hist.items() if l<=k<=r)
        checks['interval_and_histogram']+=2
    m=sum(hist.values())
    if m:
        rank=R.randint(1,m)
        s=0
        for k,v in sorted(hist.items()):
            s+=v
            if s>=rank:
                assert index.select(i,j,rank)==k
                checks['select']+=1
                break
    for invalid in (0,m+1):
        try:index.select(i,j,invalid)
        except IndexError:checks['invalid_rank']+=1
        else:raise AssertionError('invalid rank accepted')

def test_packing():
    for d in range(1,5):
        vectors=list(product(range(3),repeat=d))
        for a in vectors:
            for b in vectors:
                hist=brute_hist(a,b)
                expect=[sum(v for k,v in hist.items() if k<=t) for t in range(1-d,d)]
                assert cdf_packed(a,b)==expect
                checks['packed_cdf']+=1
    for _ in range(100):
        d=R.randint(1,25)
        a=[R.randrange(1<<80) for _ in range(d)]
        b=[R.randrange(1<<80) for _ in range(d)]
        hist=brute_hist(a,b)
        assert cdf_packed(a,b)==[sum(v for k,v in hist.items() if k<=t) for t in range(1-d,d)]
        checks['packed_large_weights']+=1

def test_updates():
    for backend in (ScanOracle,DenseOracle):
        for n,d in ((1,1),(1,6),(3,5),(7,11),(9,7)):
            for h,k in ((1,1),(1,3),(2,4),(3,2),(5,6)):
                rows=[[R.randrange(4) for _ in range(d)] for _ in range(n)]
                ds=GapIndex(rows,h,k,backend)
                for u in range(160):
                    # Hot row and repeated coordinates, then diffuse updates.
                    i=0 if u%4!=0 else R.randrange(n)
                    a=0 if u%3==0 else R.randrange(d)
                    val=R.randrange(7)
                    ds.assign(i,a,val);rows[i][a]=val
                    validate(ds,rows,i,R.randrange(n))
                    validate(ds,rows,R.randrange(n),i)
                    if u%19==0: ds.audit();checks['full_invariant_audits']+=1
                ds.audit();checks['full_invariant_audits']+=1
                activity.update(ds.stats)

def test_ranges():
    for backend in (ScanOracle,DenseOracle):
        for n,d in ((1,1),(3,5),(8,6),(11,7)):
            rows=[[R.randrange(4) for _ in range(d)] for _ in range(n)]
            ds=RangeGapIndex(rows,3,5,backend)
            for u in range(130):
                i,a,v=R.randrange(n),R.randrange(d),R.randrange(6)
                ds.assign(i,a,v);rows[i][a]=v
                l,r=sorted((R.randrange(n+1),R.randrange(n+1)))
                s,e=sorted((R.randrange(n+1),R.randrange(n+1)))
                x=[sum(rows[k][a] for k in range(l,r)) for a in range(d)]
                y=[sum(rows[k][a] for k in range(s,e)) for a in range(d)]
                hist=brute_hist(x,y)
                for t in range(-d,d+1):
                    assert ds.cdf(l,r,s,e,t)==sum(v for k,v in hist.items() if k<=t)
                    checks['group_cdf']+=1
                a,b=sorted((R.randrange(-d-1,d+2),R.randrange(-d-1,d+2)))
                assert ds.count(l,r,s,e,a,b)==sum(v for k,v in hist.items() if a<=k<=b)
                assert ds.histogram(l,r,s,e,a,b)==sorted((k,v) for k,v in hist.items() if a<=k<=b)
                checks['group_interval_and_histogram']+=2
                if hist:
                    rank=R.randint(1,sum(hist.values()));acc=0
                    for lag,m in sorted(hist.items()):
                        acc+=m
                        if acc>=rank:
                            assert ds.select(l,r,s,e,rank)==lag
                            checks['group_select']+=1;break
                if u%31==0:ds.index.audit();checks['full_invariant_audits']+=1
            activity.update(ds.index.stats)

test_packing();test_updates();test_ranges()
print(json.dumps({'seed':20261203,'assertion_groups':dict(checks),'sum_of_check_groups':sum(checks.values()),'activity_summed_over_runs':dict(activity),'status':'PASS'},indent=2,sort_keys=True))
