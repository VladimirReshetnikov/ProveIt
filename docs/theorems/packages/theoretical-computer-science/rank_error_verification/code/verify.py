#!/usr/bin/env python3
"""Exact finite audit. Ordinary arithmetic only: not an asymptotically fast MM backend."""
from fractions import Fraction as F
from random import Random
from itertools import product
import json
from pathlib import Path

rng=Random(20261202)
counts={}
def check(name, cond):
    if not cond: raise AssertionError(name)
    counts[name]=counts.get(name,0)+1

def mat(n,m,lo=-3,hi=3): return [[rng.randint(lo,hi) for _ in range(m)] for _ in range(n)]
def transpose(a): return [list(t) for t in zip(*a)]
def mm(a,b): return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def sub(a,b): return [[x-y for x,y in zip(ar,br)] for ar,br in zip(a,b)]
def zeros(n,m): return [[0]*m for _ in range(n)]
def rank(a):
    a=[list(map(F,row)) for row in a]; n=len(a); m=len(a[0]); h=0
    for j in range(m):
        piv=next((i for i in range(h,n) if a[i][j]),None)
        if piv is None: continue
        a[h],a[piv]=a[piv],a[h]; v=a[h][j]; a[h]=[x/v for x in a[h]]
        for i in range(h+1,n):
            v=a[i][j]; a[i]=[x-v*y for x,y in zip(a[i],a[h])]
        h+=1
        if h==n: break
    return h

def evalpoly(coeff,t):
    out=0
    for x in reversed(coeff): out=out*t+x
    return out

def interp(nodes,values):
    """Newton divided differences then convert to monomial basis."""
    a=list(map(F,values)); m=len(a)
    for k in range(1,m):
        for i in range(m-1,k-1,-1): a[i]=(a[i]-a[i-1])/(nodes[i]-nodes[i-k])
    p=[a[-1]]
    for i in range(m-2,-1,-1):
        q=[F(0)]*(len(p)+1)
        for j,x in enumerate(p): q[j]-=nodes[i]*x; q[j+1]+=x
        q[0]+=a[i]; p=q
    return p

def diagonals(n): return [[(d-j,j) for j in range(max(0,d-n+1),min(n-1,d)+1)] for d in range(2*n-1)]
def full(e,r):
    ds=diagonals(len(e)); return [[sum(e[i][j]*2**(k*j) for i,j in d) for d in ds] for k in range(r)]
def compact(e,r):
    ff=full(e,r); return [ff[k][d] for d,positions in enumerate(diagonals(len(e))) for k in range(min(r,len(positions)))]
def fold_by_band(a,b,c,r):
    n=len(a); M=2*n-1; L=M+r-1; ts=[2**i for i in range(L)]
    v=[[t**j for j in range(n)] for t in ts]; u=mm(v,a); w=mm(b,transpose(v)); z=mm(mm(v,c),transpose(v))
    outputs=[[None]*M for _ in range(r)]; muls=0
    for rowstart in range(0,L,r):
        rowend=min(L,rowstart+r)
        for colstart in (rowstart,rowstart+r):
            if colstart>=L: continue
            colend=min(L,colstart+r); block=mm(u[rowstart:rowend],[row[colstart:colend] for row in w]); muls+=1
            for i in range(rowstart,min(rowend,M)):
                for j in range(max(i,colstart),min(i+r,colend)):
                    assert outputs[j-i][i] is None
                    outputs[j-i][i]=block[i-rowstart][j-colstart]-z[i][j]
    assert all(v is not None for row in outputs for v in row)
    check('band block-count bound',muls<=2*((L+r-1)//r))
    return [interp(ts[:M],row) for row in outputs]

def kernel_q(r):
    # product (Y-2^k X), entries indexed by exponent of X and Y
    q={(0,0):1}
    for k in range(r):
        nxt={}
        for (i,j),x in q.items():
            nxt[i,j+1]=nxt.get((i,j+1),0)+x
            nxt[i+1,j]=nxt.get((i+1,j),0)-2**k*x
        q=nxt
    return q

def embed_kernel(n,r,h):
    out=zeros(n,n)
    for (i,j),x in kernel_q(r).items():
        for a,row in enumerate(h):
            for b,y in enumerate(row): out[i+a][j+b]+=x*y
    return out

def linear_matrix(n,r):
    return [[(2**(k*j) if i+j==d else 0) for i in range(n) for j in range(n)]
            for d,ds in enumerate(diagonals(n)) for k in range(min(r,len(ds)))]

def inverse_transform(n,x):
    # x is n by p, solve V x' = x by interpolation of each column
    ts=[2**i for i in range(n)]
    return transpose([interp(ts,c) for c in transpose(x)])

def restriction(n,p,r):
    s=max(1,r//2); q=n if r==1 else n//(2*s)
    ua=zeros(n,p); wb=zeros(p,n); blocks=[]
    for b in range(q):
        start=b if r==1 else 2*b*s; end=start if r==1 else start+s
        a=mat(s,p); bmat=mat(p,s)
        for i in range(s): ua[start+i]=a[i]
        for j in range(p): wb[j][end:end+s]=bmat[j]
        blocks.append((start,end,mm(a,bmat)))
    a=inverse_transform(n,ua); b=transpose(inverse_transform(n,transpose(wb)))
    coeff=full(mm(a,b),r)
    for i0,j0,expected in blocks:
        for i in range(s):
            for j in range(s):
                k=j0+j-i0-i
                check('valid disjoint-band index',0<=k<r)
                check('direct-sum restriction exact',evalpoly(coeff[k],2**(i0+i))==expected[i][j])

def omega(a,b,c):
    x,y,z=sorted((a,b,c),reverse=True)
    return x+y+(max(F(0),(x+y)*z-x*y)**2/(4*x*y*z) if z else 0)

def law(k,r):
    if k==0 or r>=2*k: return F(2)
    return max(F(2),1+k+r*r/(4*k))

for n in range(1,8):
    for r in range(1,n+1):
        H=linear_matrix(n,r)
        check('compact measurement count',len(H)==2*n*r-r*r)
        check('compact measurement full rank',rank(H)==len(H))
        for p in (1,2,n,n+1):
            a,b,c=mat(n,p),mat(p,n),mat(n,n); e=sub(mm(a,b),c)
            check('band schedule and interpolation',fold_by_band(a,b,c,r)==full(e,r))
            # Gradient of Q with respect to a C coordinate, verified by exact central difference.
            ss=compact(e,r); idx=rng.randrange(n*n); ii,jj=divmod(idx,n)
            cp=[row[:] for row in c]; cm=[row[:] for row in c]; cp[ii][jj]+=1; cm[ii][jj]-=1
            qp=sum(x*x for x in compact(sub(mm(a,b),cp),r)); qm=sum(x*x for x in compact(sub(mm(a,b),cm),r))
            check('scalar gradient identity', F(qp-qm,2)==-2*sum(row[idx]*val for row,val in zip(H,ss)))
            # Explicit independent rectangular products embedded through Vandermonde transforms.
            restriction(n,p,r)
        for t in range(1,r+1):
            for _ in range(8):
                e=mm(mat(n,t),mat(t,n))
                check('low-rank detector', any(compact(e,r))==any(x for row in e for x in row))
                # Product verification: C is the true product minus a constructed low-rank error.
                a,b=mat(n,t),mat(t,n); c=sub(mm(a,b),e)
                check('promised residual reconstruction',compact(sub(mm(a,b),c),r)==compact(e,r))
        if r<n:
            e=embed_kernel(n,r,[[1]])
            check('explicit rank-r+1 kernel witness',rank(e)==r+1 and not any(compact(e,r)))
            for _ in range(4):
                h=mat(n-r,n-r)
                e=embed_kernel(n,r,h)
                check('kernel multiple vanishes',not any(compact(e,r)))
                check('kernel minimum rank',not any(x for row in e for x in row) or rank(e)>=r+1)
        # Compact vs full zero sets.
        for _ in range(10):
            e=mat(n,n,-1,1)
            check('compact/full equivalence',any(compact(e,r))==any(x for row in full(e,r) for x in row))

# Complete {-1,0,1} matrix enumeration in dimensions <=3.
for n in range(1,4):
    for flat in product((-1,0,1),repeat=n*n):
        e=[list(flat[i*n:(i+1)*n]) for i in range(n)]
        for r in range(1,n+1):
            s=compact(e,r)
            if not any(s) and any(flat): check('exhaustive nonzero kernel rank',rank(e)>r)
            check('exhaustive compact/full zero-set equality',any(s)==any(v for row in full(e,r) for v in row))

# Exact rational phase expression, no floating arithmetic.
for i in range(81):
    k=F(i,40)
    for j in range(41):
        r=F(j,40)
        check('two-parameter law', law(k,r)==max(F(2),1-r+omega(r,k,r)))
        check('full-product comparison',law(k,r)<=omega(F(1),k,F(1)))
        check('input size bound',law(k,r)>=max(2,1+k))
        if k<=F(1,2): check('thin-product quadratic phase',law(k,r)==2)
        if F(1,2)<k<1: check('quadratic threshold',(law(k,r)==2)==(r*r<=4*k*(1-k)))
for j in range(101):
    r=F(j,100)
    check('square law',law(F(1),r)==2+r*r/4)
    check('strict square saving',(law(F(1),r)<F(9,4))==(r<1))

# Distinguish the promise from output sparsity and check rank-one input perturbations.
for n in range(1,7):
    for p in (1,n,n+1):
        a=[[1]*p for _ in range(n)]; b=[[1]*n for _ in range(p)]; c=mm(a,b)
        for m,other,which in [(a,b,'A'),(b,a,'B'),(c,None,'C')]:
            for i,row in enumerate(m):
                for j in range(len(row)):
                    m[i][j]+=1; e=sub(mm(a,b),c)
                    check('input access adversary',rank(e)==1 and any(compact(e,1)))
                    m[i][j]-=1
report={'seed':20261202,'status':'PASS','checks':dict(sorted(counts.items())),'total':sum(counts.values()),'scope':'Exact integer/rational finite audit; naive matrix multiplication and interpolation, not a fast-MM benchmark or universal proof.'}
print(json.dumps(report,indent=2)); (Path(__file__).resolve().parents[1]/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
