"""Reproducible semantic and scheduler checks. Run python verify.py."""
from branchmode import BranchMode, brute
from random import Random
from math import sqrt
import json


def check(a,ref,v,l,r):
    c,f=a.mode(v,l,r)
    g,cs=brute(ref[v],l,r)
    assert f==g and c in cs,(v,l,r,c,f,g,cs)
    cc,k=a.clipped(v,l,r)
    assert k==min(a.F,g) and a.frequency(v,cc,l,r)>=k


def update(a,ref,v,p,c):
    x=list(ref[v]); x[p]=c
    w=a.set(v,p,c); assert w==len(ref)
    ref.append(tuple(x))
    return w


def exercise(seed,n,F,b,h,updates):
    rng=Random(seed)
    root=tuple(rng.randrange(-2,6) for _ in range(n))
    a=BranchMode(root,F,b,h); ref=[root]
    # Chains force pending jobs to complete; high branching and replay exercise
    # shared charges and old snapshots. Root has heavy and light colors.
    cur=0
    for t in range(updates):
        if t%80<40:
            parent=cur
        elif t%80<60:
            parent=rng.randrange(len(ref))
        else:
            parent=min(2*h-1,len(ref)-1) if t%2 else rng.randrange(len(ref))
        p=rng.randrange(n)
        c=ref[parent][p] if t%11==0 else (rng.randrange(-3,8) if t%5 else -2)
        cur=update(a,ref,parent,p,c)
        for v in (cur,parent,rng.randrange(len(ref))):
            l=rng.randrange(n);r=rng.randrange(l+1,n+1)
            check(a,ref,v,l,r)
            assert a.get(v,p)==ref[v][p]
        if t%31==0:
            a.validate_scheduler()
    a.validate_scheduler()
    for v in rng.sample(range(len(ref)),min(12,len(ref))):
        for l in range(n):
            for r in range(l+1,n+1):
                check(a,ref,v,l,r)
    return dict(n=n,F=F,block=b,h=h,updates=updates,queries=a.query_count,
                promotions=a.promotions,completed=a.completed,pending=a.promotions-a.completed,
                charged=len(a.charged),max_ready_distance=a.max_ready_distance,
                quantum=a.quantum,max_update_steps=a.max_update_steps,
                max_job_steps=a.max_job_steps,light_window_writes=a.light_edits)


def exhaustive():
    # All binary arrays of length five; all one-step substitutions, all ranges.
    q=0; u=0
    for bits in range(32):
        x=tuple((bits>>i)&1 for i in range(5))
        for F in (1,2,5):
            a=BranchMode(x,F,2,2); ref=[x]
            for p in range(5):
                for c in (0,1,2):
                    update(a,ref,0,p,c);u+=1
            for v in range(len(ref)):
                for l in range(5):
                    for r in range(l+1,6):
                        check(a,ref,v,l,r);q+=1
    return dict(updates=u,queries=q)


def exponents():
    t=(62-sqrt(977))/47; a=1-t/2; b=1-t; s=a/b
    w=1+s+1/(4*s)
    P=b*(8/5+s+w/5)-t/5
    assert abs(P-2*t)<1e-12
    assert t>b*(w-2) and a>t and s>1 and 1+t/2>P
    weak=61/93
    return dict(t=t,light=t/2,heavy=a,outer=b,s=s,omega=w,
                checkpoint=P,initial=1+t/2,L_min=b*(w-2),square_only=weak,
                published=0.655994,saving=0.655994-t)


if __name__=='__main__':
    out={'exponents':exponents(),'exhaustive':exhaustive(),
         'branching':[exercise(1701,29,3,7,5,400),
                      exercise(1702,17,1,4,1,260),
                      exercise(1703,24,6,8,8,360),
                      exercise(1704,11,11,3,3,180),
                      exercise(1705,35,4,9,13,420)]}
    print(json.dumps(out,indent=2))
