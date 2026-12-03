"""Deterministic differential and exhaustive tests; run python test_sbrg.py."""
import random
from itertools import product
from sbrg import SBRG


def check(ds, naive, u,v,l,r,k=None):
    x,y=naive[u],naive[v]
    assert ds.inner(u,v,l,r)==sum(x[i]*y[i] for i in range(l,r))
    masses=[(x[i]-y[i])**2 for i in range(l,r)]
    s=sum(masses)
    assert ds.distance2(u,v,l,r)==s
    if k is None: k=max(1,(s+1)//2)
    rem=k;expected=None
    for i,t in enumerate(masses,l):
        rem-=t
        if rem<=0: expected=i;break
    assert ds.select(u,v,l,r,k)==expected
    assert ds.select(u,v,l,r,s+1) is None


def trial(seed,n,h,b,K,mode,binary,kind,updates,bridge):
    rng=random.Random(seed)
    value=lambda: rng.randrange(2) if binary else rng.randrange(-5,6)
    root=[value() for _ in range(n)];naive=[root]
    ds=SBRG(root,h,b,K,updates+1,mode,bridge)
    checks=0
    for t in range(updates):
        if kind=='chain': p=len(naive)-1
        elif kind=='star': p=0
        elif kind=='replay': p=max(0, min(len(naive)-1,2*h-1)) if t%3 else len(naive)-1
        else: p=rng.randrange(len(naive))
        i=rng.randrange(n);v=naive[p][i] if t%7==0 else value()
        w=ds.set(p,i,v);a=naive[p].copy();a[i]=v;naive.append(a)
        assert w==len(naive)-1 and ds.get(w,i)==v
        for _ in range(6):
            u,v=rng.randrange(len(naive)),rng.randrange(len(naive))
            l,r=sorted((rng.randrange(n+1),rng.randrange(n+1)))
            check(ds,naive,u,v,l,r);checks+=1
    ds.audit()
    return checks,ds.promotions,ds.freezes,ds.bridge_point_adds


def main():
    tot=[0]*4;cases=0
    for seed in range(12):
        for binary,kind,mode,bridge in product((False,True),('chain','random','replay','star'),('scan','table'),('tree','block')):
            n=(3,5,8,13)[seed%4];h=1+seed%4;b=1<<(seed%3);b=min(b,1<<(n-1).bit_length());K=1+seed%5
            vals=trial(seed,n,h,b,K,mode,binary,kind,36,bridge)
            tot=[a+b for a,b in zip(tot,vals)];cases+=1
    # Exhaustive ranges and all valid selection ranks on a binary forked history.
    for bridge in ('tree','block'):
        ds=SBRG([0,0,0,0],1,2,3,100,'table',bridge);naive=[[0]*4]
        for p in range(6):
            for i in range(4):
                x=naive[p].copy();x[i]^=1;ds.set(p,i,x[i]);naive.append(x)
        for u,v in product(range(len(naive)),repeat=2):
            for l in range(5):
                for r in range(l,5):
                    for k in range(1,6):
                        check(ds,naive,u,v,l,r,k);tot[0]+=1
        ds.audit()
    print(f'PASS: {cases} random/adversarial histories + two exhaustive binary histories')
    print(f'Range/selection differential checks: {tot[0]:,}')
    print(f'Promotions in trials: {tot[1]:,}; freezes: {tot[2]:,}; nonzero bridge point adds: {tot[3]:,}')
    print('Both bridge representations and substitute static oracles passed; AF-F14 itself not implemented or tested.')

if __name__=='__main__': main()
