#!/usr/bin/env python3
"""Reference implementation of exact shifted-bucket recombination.
SymPy is used for local factorization, Hensel lifting, squarefree preprocessing,
and an independent comparison oracle. The new recombination is implemented here.
This is a correctness experiment, not the asymptotically fast bit implementation.
"""
import itertools as it
import math
import random
import warnings
from functools import reduce
from sympy import Poly, Symbol, ZZ, factor_list, nextprime, isprime
from sympy.polys.factortools import dup_zz_hensel_lift
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore', category=SymPyDeprecationWarning)
x=Symbol('x')

def asc(f): return [int(c) for c in reversed(f.all_coeffs())]
def trim(a):
    a=list(a)
    while len(a)>1 and a[-1]==0: a.pop()
    return a

def mul(a,b,q):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]=(c[i+j]+u*v)%q
    return trim(c)

def quotient_monic(a,b,q):
    a=[v%q for v in a]; b=[v%q for v in b]
    assert b[-1]==1
    c=[0]*(len(a)-len(b)+1)
    for i in range(len(c)-1,-1,-1):
        c[i]=a[i+len(b)-1]
        for j,v in enumerate(b): a[i+j]=(a[i+j]-c[i]*v)%q
    assert not any(a)
    return trim(c)

def center(a,q): return a-q if 2*a>q else a

def sums(vectors,q,n):
    out=[((0,)*n,0)]
    for i,v in enumerate(vectors):
        out += [(tuple((a+b)%q for a,b in zip(u,v)),m|(1<<i)) for u,m in out]
    return out

def find_shift(left,W,B):
    intervals=[]
    for v,_ in left:
        for a in v:
            lo=(a-B)%W; hi=(a+B)%W
            if lo<=hi: intervals.append((lo,hi))
            else: intervals.extend(((0,hi),(lo,W-1)))
    cursor=0
    for lo,hi in sorted(intervals):
        if lo>cursor: break
        cursor=max(cursor,hi+1)
    assert cursor<W
    return cursor

def primitive_from_asc(a):
    g=math.gcd(*a)
    if a[-1]<0: g=-g
    return Poly.from_list([v//g for v in reversed(a)],x,domain=ZZ)

def good_prime(f,p=2):
    while True:
        if isprime(p) and int(f.LC())%p:
            a=Poly(f.as_expr(),x,modulus=p)
            if a.gcd(a.diff()).degree()==0: return int(p)
        p=int(nextprime(p))

def recover(f,p=None,exhaustive=False):
    assert f.domain==ZZ and f.degree()>0 and f.LC()>0 and f.content()==1
    assert f.gcd(f.diff()).degree()==0
    p=good_prime(f) if p is None else p
    assert isprime(p) and int(f.LC())%p
    fm=Poly(f.as_expr(),x,modulus=p)
    assert fm.gcd(fm.diff()).degree()==0
    _,fs=fm.factor_list()
    assert all(e==1 for _,e in fs)
    local=[g.monic() for g,_ in fs]
    n=int(f.degree()); b=max(1,*(abs(c).bit_length() for c in asc(f)))
    ell=int(f.LC()); r=len(local); d=min(int(g.degree()) for g in local); k=r//2
    G=(n+1)*2**(n+b); B=n*G
    W=p
    while W<=n*2**k*(2*B+1): W*=p
    R=((n+1)**2*G*W)**n
    Q=p; a=1
    while Q<=2*W or Q<=2*ell*G or Q**d<=R:
        Q*=p; a+=1
    assert Q%W==0
    h=dup_zz_hensel_lift(p,[int(t) for t in f.all_coeffs()],
                         [[int(t) for t in g.all_coeffs()] for g in local],a,ZZ)
    H=[[int(c)%Q for c in reversed(t)] for t in h]
    prod=reduce(lambda z,t:mul(z,t,Q),H,[ell%Q]); assert prod==trim([v%Q for v in asc(f)])
    vs=[]
    for t in H:
        v=mul(quotient_monic(asc(f),t,Q),[i*t[i]%Q for i in range(1,len(t))],Q)
        vs.append(tuple(v+[0]*(n-len(v))))
    L=sums(vs[:k],Q,n)
    U=sums([tuple((-a)%Q for a in v) for v in vs[k:]],Q,n)
    shift=find_shift(L,W,B)
    def key(v): return tuple(((a-shift)%Q)//W for a in v)
    def groups(data):
        return {key_: [m for _,m in grp] for key_,grp in it.groupby(sorted((key(v),m) for v,m in data),lambda t:t[0])}
    left=groups(L); right=groups(U)
    labels=[0]*r; rows=0; pairs=0; buckets=0
    def refine(mask):
        nonlocal labels,rows
        dic={}; labels=[dic.setdefault((lab,(mask>>i)&1),len(dic)) for i,lab in enumerate(labels)]; rows+=1
    for key_ in sorted(left.keys() & right.keys()):
        aa,bb=left[key_],right[key_]; buckets+=1; pairs+=len(aa)*len(bb)
        a0,b0=aa[0],bb[0]
        refine(a0|(b0<<k))
        for m in aa[1:]: refine(m^a0)
        for m in bb[1:]: refine((m^b0)<<k)
    blocks={}
    for i,lab in enumerate(labels): blocks.setdefault(lab,[]).append(i)
    out=[]
    for inds in blocks.values():
        h=reduce(lambda z,i:mul(z,H[i],Q),inds,[ell%Q])
        out.append(primitive_from_asc([center(t,Q) for t in h]))
    assert reduce(lambda a,b:a*b,out,Poly(1,x,domain=ZZ))==f
    if exhaustive:
        # Independently derive true blocks from the integer-factorization oracle.
        _,truth=f.factor_list()
        true_blocks=[]
        for g,e in truth:
            assert e==1
            gm=Poly(g.as_expr(),x,modulus=p)
            true_blocks.append(sum(1<<i for i,t in enumerate(local) if gm.rem(t).is_zero))
        assert set(true_blocks)=={sum(1<<i for i in v) for v in blocks.values()}
        def valid(mask): return all((mask&t) in (0,t) for t in true_blocks)
        for v,ma in L:
            for u,mb in U:
                mask=ma|(mb<<k)
                gap=max(abs(center((a-z)%Q,Q)) for a,z in zip(v,u))
                assert (key(v)==key(u))==valid(mask)
                assert (gap<W)==valid(mask)
                assert (gap<=B)==valid(mask)
    stats=dict(n=n,b=b,p=p,r=r,min_degree=d,precision=Q.bit_length(),
               bucket_width_bits=W.bit_length(),half_records=len(L)+len(U),
               matching_pairs=pairs,matching_buckets=buckets,refinement_rows=rows,
               true_factors=len(out))
    return out,stats

def factor_general(f):
    if f.is_zero: raise ValueError('zero polynomial has no finite irreducible factorization')
    c,parts=f.sqf_list()
    out=[]
    for h,e in parts:
        for g in recover(h)[0]: out.append((g,e))
    return int(c),out

def canon(fs): return sorted((tuple(int(c) for c in g.all_coeffs()),int(e)) for g,e in fs)

def check(f,p=None,exhaustive=True):
    f=Poly(f,x,domain=ZZ).primitive()[1]
    if f.LC()<0: f=-f
    if f.degree()<1 or f.gcd(f.diff()).degree()>0: return None
    out,stats=recover(f,p,exhaustive)
    assert canon([(g,1) for g in out])==canon(f.factor_list()[1])
    return stats

if __name__=='__main__':
    import json
    rng=random.Random(20261202)
    examples=[('nonmonic',(2*x+3)*(3*x*x+x+1)*(x-2),None),
              ('irreducible V4',x**4-10*x*x+1,5),
              ('cyclotomic mix',x**12-1,5),
              ('large prime',(2*x-123456789)*(x*x+x+1),2**61-1),
              ('large height',(x-2**256-1)*(3*x+2**200+1)*(x*x+1),None),
              ('all subsets valid',math.prod(x-i for i in range(1,21)),101)]
    for name,expr,p in examples:
        stats=check(expr,p,name!='all subsets valid'); print(name,json.dumps(stats,sort_keys=True))
    count=0; trials=0
    while count<160:
        trials+=1
        if trials%2:
            expr=sum(rng.randint(-20,20)*x**i for i in range(rng.randint(2,10)+1))
        else:
            expr=math.prod(sum(rng.randint(-9,9)*x**i for i in range(rng.randint(1,4)+1)) for _ in range(rng.randint(1,3)))
        stats=check(expr)
        if stats is not None: count+=1
    print(f'PASS: {count} random squarefree cases ({trials} attempts), exhaustive subset and bucket comparisons')
    for expr in [-12*(2*x+1)**3*(x*x+1)**2*x, 77, x**8, -5*(x**4-10*x*x+1)**2*(x-2)]:
        f=Poly(expr,x,domain=ZZ); c,fs=factor_general(f); C,FS=f.factor_list()
        assert c==C and canon(fs)==canon(FS)
    print('PASS: 4 general cases (repeated factors, content, constant, and zero root)')
