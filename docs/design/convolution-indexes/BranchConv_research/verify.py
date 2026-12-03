"""Deterministic semantic and schedule regression tests; no external dependencies."""
import json, random
from branchconv import BranchConv

rng=random.Random(20261203)
counts={'updates':0,'range_queries':0,'coefficient_queries':0,'get_queries':0,
        'invariant_checks':0,'jobs':0,'promotions':0,'rebuild_ticks':0,
        'max_budget_fraction':0.0,'adversarial_replay_cases':0,'dynip_queries':0,'cross_version_queries':0}

def reduce(x,m): return x if m is None else x%m

def brute(a,b):
    c=[0]*(2*len(a)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def verify_version(ds,v,a,b,exhaustive=False):
    ds.check_invariants(v); counts['invariant_checks']+=1
    c=brute(a,b); n=len(a); m=ds.modulus
    for side, arr in enumerate((a,b)):
        for i in (range(n) if exhaustive else (rng.randrange(n),)):
            assert ds.get(v,side,i)==reduce(arr[i],m)
            counts['get_queries']+=1
    intervals=[(0,2*n-2),(0,0),(2*n-2,2*n-2)]
    if exhaustive:
        intervals += [(i,j) for i in range(2*n-1) for j in range(i,2*n-1)]
    else:
        intervals += [tuple(sorted((rng.randrange(2*n-1),rng.randrange(2*n-1)))) for _ in range(3)]
    for lo,hi in intervals:
        p=[rng.randrange(-7,8) for _ in range(ds.degree+1)]
        expected=sum(c[k]*sum(x*k**j for j,x in enumerate(p)) for k in range(lo,hi+1))
        assert ds.range_query(v,lo,hi,p)==reduce(expected,m),(a,b,lo,hi,p)
        counts['range_queries']+=1
        assert ds.range_query(v,lo,hi)==reduce(sum(c[lo:hi+1]),m)
        counts['range_queries']+=1
    for i in (range(len(c)) if exhaustive else (rng.randrange(len(c)),)):
        assert ds.coefficient(v,i)==reduce(c[i],m)
        counts['coefficient_queries']+=1

def update(ds, triple, side,i,x,assign):
    v,a,b=triple; a,b=a[:],b[:]
    arr=(a,b)[side]
    if assign:
        w=ds.assign(v,side,i,x); arr[i]=x
    else:
        w=ds.add(v,side,i,x); arr[i]+=x
    arr[i]=reduce(arr[i],ds.modulus)
    counts['updates']+=1
    counts['max_budget_fraction']=max(counts['max_budget_fraction'],ds.last_ticks/ds.budget)
    assert ds.last_ticks<=ds.budget
    return w,a,b

def collect(ds):
    assert sum(j.ticks for j in ds.jobs)==ds.total_ticks
    assert all(j.ticks<=ds.work_bound for j in ds.jobs)
    counts['jobs']+=len(ds.jobs); counts['promotions']+=ds.rotations
    counts['rebuild_ticks']+=ds.total_ticks

for n in (1,2,3,5,9,16,31):
    for B in sorted(set((1,min(2,n),min(4,n),n))):
        for mod in (None,2,17,998244353):
            a=[reduce(rng.randrange(-5,6),mod) for _ in range(n)]
            b=[reduce(rng.randrange(-5,6),mod) for _ in range(n)]
            ds=BranchConv(a,b,B,degree=3,modulus=mod)
            history=[(ds.root,a,b)]
            # A long trunk ensures multiple promotions even for the largest block.
            for step in range(3*B+5):
                new=update(ds,history[-1],rng.randrange(2),rng.randrange(n),rng.randrange(-12,13),step%2==0)
                history.append(new)
                verify_version(ds,*new)
            # Arbitrary online branching, re-reading ancestors and nonlatest siblings.
            for step in range(90):
                parent=rng.choice(history)
                new=update(ds,parent,rng.randrange(2),rng.randrange(n),rng.randrange(-12,13),step%2==0)
                history.append(new)
                verify_version(ds,*new)
                other=rng.choice(history)
                verify_version(ds,*other)
                if new[0].base is other[0].base:
                    c=brute(new[1],other[2]); lo,hi=sorted((rng.randrange(len(c)),rng.randrange(len(c))))
                    p=(2,-3,4,1)
                    expected=sum(c[k]*sum(x*k**j for j,x in enumerate(p)) for k in range(lo,hi+1))
                    assert ds.cross_range(new[0],other[0],lo,hi,p)==reduce(expected,mod)
                    counts["cross_version_queries"]+=1
            verify_version(ds,*history[0],exhaustive=n<=5)
            collect(ds)

# Replay a checkpoint, then create independent sibling checkpoints at one boundary.
for B in (1,3,8,16):
    n=16; ds=BranchConv([1]*n,[2]*n,B,degree=2)
    root=(ds.root,[1]*n,[2]*n); checkpoint=root
    for i in range(B): checkpoint=update(ds,checkpoint,0,i,2,False)
    job=checkpoint[0].pending
    assert job is not None
    siblings=[]
    for i in range(4*B+5):
        child=update(ds,checkpoint,1,i%n,i-7,True); siblings.append(child)
        verify_version(ds,*child)
    assert job.result is not None, 'replayed parent should finish job early'
    for s in siblings[:5]:
        branch=s
        for i in range(2*B+1): branch=update(ds,branch,i%2,i%n,i-3,False)
        verify_version(ds,*branch,exhaustive=False)
    verify_version(ds,*checkpoint); verify_version(ds,*root)
    # Siblings at the next checkpoint must capture different immutable inputs.
    parent=checkpoint
    for i in range(B-1): parent=update(ds,parent,0,i,1,False)
    s1=update(ds,parent,0,0,101,True); s2=update(ds,parent,0,0,-99,True)
    assert s1[0].pending is not s2[0].pending
    for _ in range(B):
        s1=update(ds,s1,1,0,1,False); s2=update(ds,s2,1,0,-1,False)
    verify_version(ds,*s1); verify_version(ds,*s2); verify_version(ds,*parent)
    counts['adversarial_replay_cases']+=1; collect(ds)

# Classical DynIP reduction: reverse pattern, pad, select alignment coefficient.
for m in (1,2,5,12):
    n=2*m; pattern=[rng.randrange(-8,9) for _ in range(m)]
    text=[rng.randrange(-8,9) for _ in range(n)]
    ds=BranchConv(pattern[::-1]+[0]*m,text,max(1,m//2)); v=ds.root
    for step in range(30):
        if step%2:
            j=rng.randrange(m); val=rng.randrange(-8,9); pattern[j]=val
            v=ds.assign(v,0,m-1-j,val)
        else:
            j=rng.randrange(n); val=rng.randrange(-8,9); text[j]=val
            v=ds.assign(v,1,j,val)
        for i in range(n-m+1):
            assert ds.coefficient(v,i+m-1)==sum(pattern[j]*text[i+j] for j in range(m))
            counts['dynip_queries']+=1

print(json.dumps({'status':'PASS','seed':20261203,'backend':'schoolbook, logical yields',**counts},indent=2))
