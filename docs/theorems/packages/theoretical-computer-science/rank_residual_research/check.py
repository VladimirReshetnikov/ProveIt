#!/usr/bin/env python3
"""Exact small-case checks for the residual-recovery paper.
No external dependencies. Schoolbook arithmetic, NOT a fast implementation.
"""
from fractions import Fraction as Q
from functools import reduce
from math import factorial, sqrt
from pathlib import Path
import csv, json, random

HERE = Path(__file__).resolve().parent

def zero(m,n): return [[0 for _ in range(n)] for _ in range(m)]
def shape(A): return len(A),len(A[0])
def tr(A): return [list(row) for row in zip(*A)]
def mm(A,B):
    m,k=shape(A); l,n=shape(B); assert k==l
    return [[sum(A[i][s]*B[s][j] for s in range(k)) for j in range(n)] for i in range(m)]
def add(A,B,sgn=1):
    assert shape(A)==shape(B)
    return [[a+sgn*b for a,b in zip(x,y)] for x,y in zip(A,B)]
def neg(A): return [[-v for v in r] for r in A]
def prod(chain): return reduce(mm,chain)
def rows(A,I): return [A[i][:] for i in I]
def cols(A,J): return [[row[j] for j in J] for row in A]
def identity(m,n,k): return [[int(i==j and i<k) for j in range(n)] for i in range(m)]
def rngmat(m,n,rng,span=5): return [[rng.randint(-span,span) for j in range(n)] for i in range(m)]

def pivots(A):
    """Column basis from row elimination; exact, not fast."""
    M=[list(map(Q,row)) for row in A]; m,n=shape(M); r=0; J=[]
    for j in range(n):
        i=next((i for i in range(r,m) if M[i][j]),None)
        if i is None: continue
        M[r],M[i]=M[i],M[r]
        p=M[r][j]
        for i in range(r+1,m):
            if M[i][j]:
                t=M[i][j]/p
                for z in range(j,n): M[i][z]-=t*M[r][z]
        J.append(j); r+=1
        if r==m: break
    return J

def independent_rank(A):
    """Independent rank check by recursive scalar Schur complements."""
    A=[list(map(Q,r)) for r in A]; count=0
    while A and A[0]:
        pos=next(((i,j) for i,row in enumerate(A) for j,x in enumerate(row) if x),None)
        if pos is None: break
        i,j=pos; A[0],A[i]=A[i],A[0]
        for row in A: row[0],row[j]=row[j],row[0]
        p=A[0][0]
        A=[[A[i][j]-A[i][0]*A[0][j]/p for j in range(1,len(A[0]))] for i in range(1,len(A))]
        count+=1
    return count

def inverse(A):
    n,m=shape(A); assert n==m
    M=[list(map(Q,row))+list(map(Q,eye)) for row,eye in zip(A,identity(n,n,n))]
    for j in range(n):
        i=next(i for i in range(j,n) if M[i][j]); M[j],M[i]=M[i],M[j]
        p=M[j][j]; M[j]=[v/p for v in M[j]]
        for i in range(n):
            if i!=j:
                c=M[i][j]; M[i]=[a-c*b for a,b in zip(M[i],M[j])]
    return [row[n:] for row in M]

def H(k,d,T):
    return [[0 if j<i else factorial(j)//factorial(j-i)*T**(j-i) for j in range(d)] for i in range(k)]

def convolution(a,b):
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return out

def shift(C,k,T):
    """The reverse-factorial convolution of Lemma 3.3, not dense MM."""
    m,p=shape(C); fact=[factorial(j) for j in range(m)]
    g=[Q(T**j,fact[j]) for j in range(m)]
    out=zero(k,p)
    for z in range(p):
        f=[fact[j]*C[j][z] for j in reversed(range(m))]
        v=convolution(f,g)
        for i in range(k): out[i][z]=v[m-1-i]
    return out

def dimensions(chain): return [len(chain[0])]+[len(A[0]) for A in chain]
def height(chains,C):
    D=max(max(dimensions(ch)) for ch in chains); ell=max(map(len,chains)); J=len(chains)
    U=2+D+J+sum(x*x for A in [C]+[A for ch in chains for A in ch] for row in A for x in row)
    return U,D,ell

def seed(U,ell,k): return U**(k*(k+2*ell+3)+1)

def fan(chain):
    ds=dimensions(chain); t=min(range(len(ds)),key=ds.__getitem__)
    if t==0: return prod(chain)
    left=chain[t-1]
    for A in reversed(chain[:t-1]): left=mm(A,left)
    if t==len(chain): return left
    right=prod(chain[t:])
    return mm(left,right)

def left_sketch(live,C,k,T):
    h=H(k,len(C),T); out=neg(shift(C,k,T))
    for ch in live: out=add(out,reduce(mm,[h]+ch))
    return out

def right_sketch(live,C,k,T):
    h=tr(H(k,len(C[0]),T)); out=neg(tr(shift(tr(C),k,T)))
    for ch in live:
        v=h
        for A in reversed(ch): v=mm(A,v)
        out=add(out,v)
    return out

def recover(chains,C,absorb=False):
    """Returns dense residual + optional skeleton; only the narrow fans are formed densely before reconstruction."""
    U,D,ell=height(chains,C); m,p=shape(C); cap=min(m,p)
    k=1; live=list(chains); Cw=[r[:] for r in C]; trials=[]; absorbed=0
    while True:
        trials.append(k)
        if absorb:
            remaining=[]
            for ch in live:
                if min(dimensions(ch))<k:
                    Cw=add(Cw,fan(ch),-1); absorbed+=1
                else: remaining.append(ch)
            live=remaining
            if not live: return {'dense':neg(Cw),'trials':trials,'absorbed':absorbed,'skeleton':None}
        T=seed(U,ell,k)
        L=left_sketch(live,Cw,k,T); J=pivots(L); q=len(J)
        if q<k or k==cap: break
        k=min(2*k,cap)
    if q==0: return {'dense':zero(m,p),'trials':trials,'absorbed':absorbed,'skeleton':(0,[],[],None,None,None)}
    R=right_sketch(live,Cw,k,T); I=pivots(tr(R)); assert len(I)==q
    X=neg(cols(Cw,J)); Y=neg(rows(Cw,I))
    for ch in live:
        # Column/row restriction performed before chain contraction.
        x=cols(ch[-1],J)
        for A in reversed(ch[:-1]): x=mm(A,x)
        X=add(X,x)
        y=rows(ch[0],I)
        for A in ch[1:]: y=mm(y,A)
        Y=add(Y,y)
    Minv=inverse(rows(X,I)); F=mm(X,Minv); E=mm(F,Y)
    return {'dense':E,'trials':trials,'absorbed':absorbed,'skeleton':(q,I,J,X,Y,Minv),'factors':(F,Y)}

def verify(chains,C):
    U,D,ell=height(chains,C)
    return all(v==0 for v in left_sketch(chains,C,1,seed(U,ell,1))[0])

def W(a,b,c):
    x,y,z=sorted(map(Q,(a,b,c)),reverse=True)
    return x+y+(max(Q(0),(x+y)*z-x*y)**2/(4*x*y*z) if z else 0)
def square(r): return Q(2) if r<=Q(1,2) else 1+r+1/(4*r)
def old(r): return min(Q(9,4),max(2+r*r/4,1+2*r))

def check():
    rng=random.Random(20261203); stats={'seed_and_shift_checks':0,'compressed_cases':0,'dense_cases':0,'cases_with_absorption':0,'zero_residual_cases':0,'verification_checks':0,'lower_embedding_checks':0,'formula_grid_checks':0}
    max_seed_bits=0; max_trial=0
    for case in range(180):
        m=rng.randint(1,6); p=rng.randint(1,6); J=rng.randint(1,3)
        chains=[]
        for _ in range(J):
            dims=[m]+[rng.randint(1,6) for _ in range(rng.randint(1,3))]+[p]
            chains.append([rngmat(a,b,rng) for a,b in zip(dims,dims[1:])])
        r=rng.randint(0,min(m,p))
        target=mm(rngmat(m,r,rng),rngmat(r,p,rng)) if r else zero(m,p)
        # A deterministic adversarial cancellation at seed 2 for a rank-one column.
        if case==0 and m>=2:
            target=zero(m,p); target[0][0]=-2; target[1][0]=1
        q=independent_rank(target)
        total=zero(m,p)
        for ch in chains: total=add(total,prod(ch)); assert fan(ch)==prod(ch)
        C=add(total,target,-1)
        U,D,ell=height(chains,C)
        for k in range(1,min(m,p)+1):
            T=seed(U,ell,k); max_seed_bits=max(max_seed_bits,T.bit_length())
            assert shift(C,k,T)==mm(H(k,m,T),C)
            assert tr(shift(tr(C),k,T))==mm(C,tr(H(k,p,T)))
            L=left_sketch(chains,C,k,T); R=right_sketch(chains,C,k,T)
            assert L==mm(H(k,m,T),target) and R==mm(target,tr(H(k,p,T)))
            assert independent_rank(L)==independent_rank(R)==min(k,q)
            stats['seed_and_shift_checks']+=1
        for absorb in (False,True):
            # Test the compressed algorithm even outside its claimed optimal range;
            # correctness does not require the range restriction.
            ans=recover(chains,C,absorb)
            assert ans['dense']==target
            assert max(ans['trials'])<=2*max(1,q)
            max_trial=max(max_trial,max(ans['trials']))
            if ans['skeleton'] is not None:
                qr,I,J0,X,Y,Mi=ans['skeleton']; assert qr==q
                if qr:
                    assert X==cols(target,J0) and Y==rows(target,I)
                    assert mm(rows(X,I),Mi)==identity(q,q,q)
                    assert mm(*ans['factors'])==target
            stats['dense_cases' if absorb else 'compressed_cases']+=1
            if absorb and ans['absorbed']: stats['cases_with_absorption']+=1
        stats['zero_residual_cases']+=int(q==0)
        assert verify(chains,C)==(q==0)
        assert verify(chains,total)
        alt=[row[:] for row in total]; alt[0][0]+=1; assert not verify(chains,alt)
        stats['verification_checks']+=3
    # An explicit rank-one error annihilated by a fixed, bad evaluation seed.
    chains=[[identity(3,3,3),identity(3,3,3)]]
    target=[[-2,0,0],[1,0,0],[0,0,0]]
    C=add(identity(3,3,3),target,-1)
    assert mm(H(1,3,2),target)==zero(1,3)
    assert independent_rank(target)==1 and not verify(chains,C)
    assert recover(chains,C)['dense']==target
    stats['adversarial_bad_fixed_seed_checks']=1
    # Explicitly check all edge isolations on unequal-dimensional chains.
    for rep in range(30):
        ds=[rng.randint(2,6) for _ in range(5)]; k=rng.randint(1,min(ds)); ell=len(ds)-1
        base=[identity(ds[i],ds[i+1],k) for i in range(ell)]
        for i in range(ell):
            if i==ell-1: continue # transpose of first-edge construction
            u=rngmat(ds[i],ds[i+1],rng); v=rngmat(ds[i+1],k,rng)
            ch=[[row[:] for row in A] for A in base]; ch[i]=u
            ch[i+1]=[row+[0]*(ds[i+2]-k) for row in v]
            if i==0:
                expected=[row+[0]*(ds[-1]-k) for row in mm(u,v)]
            else:
                w=rngmat(k,ds[i],rng); ch[i-1]=w+zero(ds[i-1]-k,ds[i]);
                block=mm(mm(w,u),v); expected=[row+[0]*(ds[-1]-k) for row in block]+zero(ds[0]-k,ds[-1])
            assert prod(ch)==expected and independent_rank(expected)<=k
            stats['lower_embedding_checks']+=1
        u=rngmat(ds[0],k,rng); v=rngmat(k,ds[-1],rng); ch=[[row[:] for row in A] for A in base]
        ch[0]=[row+[0]*(ds[1]-k) for row in u]; ch[-1]=v+zero(ds[-2]-k,ds[-1]); assert prod(ch)==mm(u,v)
        stats['lower_embedding_checks']+=1
    best=(0.0,None,None)
    for ir in range(101):
        r=Q(ir,100); assert W(1,1,r)==square(r)
        if 0<r<1: assert square(r)<old(r)
        for ik in range(ir,151):
            k=Q(ik,100); f=max(Q(2),W(1,k,r)); e=max(f,W(1,1,r)); gap=float(e-f)
            if gap>best[0]: best=(gap,float(k),float(r))
            assert gap<=(17*sqrt(2)-23)/8+1e-12
            if k<=1: assert e==square(r)
            if k>=1: assert f==e
            if k<=Q(8284,10000): assert f==2
            stats['formula_grid_checks']+=1
    assert abs(best[0]-(17*sqrt(2)-23)/8)<0.002
    with (HERE/'exponents.csv').open('w',newline='') as f:
        writer=csv.writer(f); writer.writerow(['rho','prior_folded_upper','new_square_exact','compressed_kappa_equals_rho','dense_kappa_equals_rho'])
        for i in range(101):
            r=Q(i,100); writer.writerow([f'{float(r):.2f}',f'{float(old(r)):.9f}',f'{float(square(r)):.9f}',f'{float(max(Q(2),W(1,r,r))):.9f}',f'{float(square(r)):.9f}'])
    stats.update({'status':'PASS','random_seed':20261203,'max_seed_bits_in_tests':max_seed_bits,'max_trial_height':max_trial,'grid_max_gap':best[0],'grid_argmax_kappa':best[1],'grid_argmax_rho':best[2],'analytic_max_gap':(17*sqrt(2)-23)/8,'note':'Exact rational small-instance checks plus rational exponent grid; not a proof or a fast runtime benchmark.'})
    (HERE/'check-results.json').write_text(json.dumps(stats,indent=2)+'\n'); print(json.dumps(stats,indent=2))

if __name__=='__main__': check()
