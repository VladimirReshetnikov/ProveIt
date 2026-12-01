#!/usr/bin/env python3
"""Independent randomized exact-integer check of the decomposable-cubic Walsh census."""
import random, collections, json

def rank(rows):
    basis={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i in basis:x^=basis[i]
            else:
                basis[i]=x;break
    return len(basis)

def nullspace(rows,n):
    rr=list(rows); piv=[];row=0
    for c in range(n):
        j=next((j for j in range(row,len(rr)) if (rr[j]>>c)&1),None)
        if j is None:continue
        rr[row],rr[j]=rr[j],rr[row]
        for j in range(len(rr)):
            if j!=row and ((rr[j]>>c)&1):rr[j]^=rr[row]
        piv.append(c);row+=1
    out=[]
    for f in range(n):
        if f not in piv:
            x=1<<f
            for i,c in enumerate(piv):
                if (rr[i]>>f)&1:x|=1<<c
            out.append(x)
    return out

def census(n,pairs,lin,constant):
    rows=[]
    for i in range(3,n):
        rows.append(sum(1<<(j-3) for j in range(3,n) if (min(i,j),max(i,j)) in pairs))
    s=rank(rows)//2
    rad=nullspace(rows,n-3)
    cross=[]
    for v in rad:
        cross.append(sum(((sum(((v>>(j-3))&1) for j in range(3,n) if (i,j) in pairs))&1)<<i for i in range(3)))
    k=rank(cross);t=n-3-2*s-k;m=1<<(s+t)
    counts=collections.Counter()
    cases={0:[(2,7),(6,1)],1:[(4,8),(8,2)],2:[(8,16)],3:[(8,64)]}
    for value,number in cases[k]:counts[value*m]=number*(4**s)
    if sum(counts.values())<2**n:counts[0]=2**n-sum(counts.values())
    vals=[]
    for x in range(1<<n):
        b=constant^((x&7)==7)^((x&lin).bit_count()&1)
        for i,j in pairs:b^=((x>>i)&1)&((x>>j)&1)
        vals.append(1-2*b)
    w=1
    while w<len(vals):
        for a in range(0,len(vals),2*w):
            for i in range(a,a+w):
                u,v=vals[i],vals[i+w];vals[i],vals[i+w]=u+v,u-v
        w*=2
    actual=collections.Counter(map(abs,vals))
    assert actual==counts,(n,s,k,t,pairs,actual,counts)
    # Parseval + signed first Walsh moment checks.
    assert sum(z*z for z in vals)==4**n
    assert sum(vals)==(-1)**constant*2**n
    return (s,k,t)

rng=random.Random(20261201)
seen=collections.Counter();total=0
for n in range(3,13):
    trials=160 if n<=9 else 40
    for z in range(trials):
        pairs={(i,j) for i in range(n) for j in range(i+1,n) if rng.getrandbits(1)}
        inv=census(n,pairs,rng.randrange(1<<n),rng.getrandbits(1))
        seen[str(inv)]+=1;total+=1
report={"status":"all passed","trials":total,"dimensions":"3 through 12","seed":20261201,"invariants_seen":dict(sorted(seen.items()))}
print(json.dumps(report,indent=2))
