#!/usr/bin/env python3
"""Exact rational checks for the spectral-law paper. Requires sympy for Sturm tests.
The main algorithms use fractions only; SymPy is used solely as a root-count oracle.
Finite tests do not prove the spectral theorem or the asymptotic bound.
"""
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import ceil
from random import Random
from sympy import Poly, Rational, symbols


def zero(n): return [[F(0) for _ in range(n)] for _ in range(n)]
def eye(n): return [[F(i == j) for j in range(n)] for i in range(n)]
def add(a, b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a, x): return [[x*v for v in r] for r in a]
def mul(a,b):
    bt = list(zip(*b))
    return [[sum((x*y for x,y in zip(r,c)), F(0)) for c in bt] for r in a]
def tr(a): return sum((a[i][i] for i in range(len(a))), F(0))
def outer(u): return [[x*y for y in u] for x in u]
def transpose(a): return list(map(list,zip(*a)))
def det(a):
    a = [r[:] for r in a]; n=len(a); out=F(1)
    for j in range(n):
        i=next((i for i in range(j,n) if a[i][j]),None)
        if i is None: return F(0)
        if i != j: a[i],a[j]=a[j],a[i]; out=-out
        v=a[j][j]; out*=v
        for i in range(j+1,n):
            if a[i][j]:
                x=a[i][j]/v
                for l in range(j+1,n): a[i][l]-=x*a[j][l]
                a[i][j]=F(0)
    return out

def signed_matrix(aa, ids, signs):
    n=len(aa[0]); b=zero(n)
    for i, s in zip(ids,signs): b=add(b,scale(aa[i],s))
    return b

def trace_coeffs(b, k):
    """First k coefficients of det(I+yB), via traces (paper's routine)."""
    n=len(b); p=eye(n); traces=[F(0)]
    for j in range(1,k+1):
        p=mul(p,b); traces.append(tr(p))
    c=[F(1)]
    for j in range(1,k+1):
        c.append(sum(((-1)**(i-1)*c[j-i]*traces[i] for i in range(1,j+1)),F(0))/j)
    return c

def low_coeffs(aa,h):
    """Support Mobius formula, visiting at most sum binom(m,j) 3^j signs."""
    m=len(aa); out=[F(0)]*(h+1); calls=0
    for s in range(min(h,m)+1):
        for u in combinations(range(m),s):
            for r in range(s+1):
                for t in combinations(u,r):
                    factor=F((-1)**(s-r),2**r)
                    for signs in product((-1,1),repeat=r):
                        c=trace_coeffs(signed_matrix(aa,t,signs),2*h); calls+=1
                        for j in range(h+1): out[j]+=factor*c[2*j]
    return out,calls

def brute_coeffs(aa):
    """Independent principal-minor expansion, full sign enumeration."""
    n=len(aa[0]); m=len(aa); out=[F(0)]*(n//2+1)
    for signs in product((-1,1),repeat=m):
        b=signed_matrix(aa,range(m),signs)
        for j in range(n//2+1):
            for inds in combinations(range(n),2*j):
                out[j]+=det([[b[i][l] for l in inds] for i in inds])
    return [c/(2**m) for c in out]

def brute_value(aa):
    n=len(aa[0]); m=len(aa)
    return sum((det(add(eye(n),signed_matrix(aa,range(m),ss))) for ss in product((-1,1),repeat=m)), F(0))/(2**m)

def stats(aa):
    n=len(aa[0]); tau=max(map(tr,aa)); W=zero(n); S=F(0)
    for a in aa:
        W=add(W,scale(a,tr(a)))
        S+=(tr(a)**2-tr(mul(a,a)))/2
    # Certified rational bound on the operator norm of symmetric W.
    v=max(sum(map(abs,r)) for r in W)
    return S,4*v+2*tau*tau

def approx(aa,eps,q):
    n=len(aa[0]); d=n//2; S,_=stats(aa)
    if not S: return F(1),0,0
    assert 0<=q<1
    h=0; tail=S
    while h<d and tail>eps/8:
        h+=1; tail*=q
    c,calls=low_coeffs(aa,h)
    if h==d: return sum(c),h,calls
    p=[F(0)]
    for j in range(1,h+1):
        p.append((-1)**(j-1)*j*c[j]+sum(((-1)**(r-1)*c[r]*p[j-r] for r in range(1,j)),F(0)))
    R=sum(((-1)**(j-1)*p[j]/j for j in range(1,h+1)),F(0))
    assert 0<=R<=S
    H=ceil(R)+1; u=R/H; J=1
    while F(3*H,2**J)>eps/8: J+=1
    z=term=F(1)
    for j in range(1,J+1): term=term*u/j; z+=term
    return z**H,h,calls

def rat(x): return Rational(x.numerator,x.denominator)
def verify_roots(c,q):
    """Exact Sturm counts, with square-free factors for multiplicities."""
    while len(c)>1 and not c[-1]: c=c[:-1]
    d=len(c)-1
    if d==0: return 0
    x=symbols('x')
    pol=Poly(sum((-1)**j*rat(cj)*x**(d-j) for j,cj in enumerate(c)),x)
    assert pol.eval(0)!=0
    counted=0
    for fac, mult in pol.sqf_list()[1]:
        assert fac.count_roots(0,rat(q))==fac.degree(), (pol,q,fac)
        counted+=fac.degree()*mult
    assert counted==d
    return d

def random_psd(rng,n,r,den):
    a=zero(n)
    for _ in range(r):
        a=add(a,outer([F(rng.randint(-3,3),den) for _ in range(n)]))
    return a

def family(p,t=F(0)):
    n=len(p); N=2*n; eta=F(1,4); alpha=eta/(5*n)
    T=[[F(i==j)+F(1,2*N) for j in range(N)] for i in range(N)]
    cols=transpose(T); aa=[]
    for i,j in product(range(n),repeat=2):
        a=scale(add(scale(outer(cols[i]),p[i][j]),outer(cols[n+j])),alpha)
        aa.append(add(a,scale(eye(N),t)))
    return aa,T,alpha

def match_value(p,T,alpha):
    n=len(p); gram=mul(transpose(T),T); out=F(0)
    for k in range(n+1):
        for rows in combinations(range(n),k):
            for cols in combinations(range(n),k):
                ids=list(rows)+[n+j for j in cols]
                g=det([[gram[i][j] for j in ids] for i in ids]); w=F(0)
                for order in permutations(cols):
                    v=F(1)
                    for i,j in zip(rows,order): v*=p[i][j]
                    w+=v
                out+=alpha**(2*k)*g*w
    return out

def perm(p):
    n=len(p); out=F(0)
    for order in permutations(range(n)):
        a=F(1)
        for i,j in enumerate(order): a*=p[i][j]
        out+=a
    return out

def interpolate_at(xs,ys,z):
    out=F(0)
    for i,x in enumerate(xs):
        a=ys[i]
        for j,y in enumerate(xs):
            if i!=j: a*= (z-y)/(x-y)
        out+=a
    return out

def top_coeff(xs,ys):
    out=F(0)
    for i,x in enumerate(xs):
        a=ys[i]
        for j,y in enumerate(xs):
            if i!=j: a/=x-y
        out+=a
    return out

def main():
    rng=Random(20261202); root_count=0; ncases=0; stages=set()
    for n,m in [(2,3),(3,4),(4,4),(5,4),(6,3),(6,5)]:
        for _ in range(3):
            aa=[random_psd(rng,n,rng.randint(1,n),50) for _ in range(m)]
            c=brute_coeffs(aa); S,q=stats(aa); assert c[1]==S and all(x>=0 for x in c)
            root_count+=verify_roots(c,q); ncases+=1
            for h in range(n//2+1): assert low_coeffs(aa,h)[0]==c[:h+1]
            if q<1:
                for eps in [F(1,10),F(1,1000),F(1,10**6)]:
                    val,h,calls=approx(aa,eps,q); stages.add(h)
                    assert abs(val/sum(c)-1)<=eps
    print(f'{ncases} random PSD families: exact coefficients and all truncations agree; {root_count} positive effective roots counted by exact Sturm tests.')
    # Explicit noncommuting, full-rank case with nontrivial truncation.
    aa=[add(random_psd(rng,8,3,120),scale(eye(8),F(1,4000))) for _ in range(4)]
    assert mul(aa[0],aa[1])!=mul(aa[1],aa[0]); S,q=stats(aa)
    exact=brute_value(aa)
    for eps in [F(1,10),F(1,10000),F(1,10**9)]:
        val,h,calls=approx(aa,eps,q); stages.add(h); assert abs(val/exact-1)<=eps
        print(f'Full-rank 8x8: eps={eps}, h={h}, sign-coefficient evaluations={calls}, relative error={float(abs(val/exact-1)):.3g}')
    print(f'Approximation depths exercised: {sorted(stages)}')
    for n in (2,3):
        p=[[F(rng.randint(1,7),8) for _ in range(n)] for _ in range(n)]
        aa,T,alpha=family(p); exact=brute_value(aa)
        assert exact==match_value(p,T,alpha)
        assert mul(aa[0],aa[-1])!=mul(aa[-1],aa[0]); assert all(x>0 for a in aa for r in a for x in r)
        # Scaling all amplitudes by z isolates the top coefficient.
        xs=[F(i,n+1) for i in range(1,n+2)]
        ys=[match_value([[z*x for x in row] for row in p],T,alpha) for z in xs]
        assert top_coeff(xs,ys)==alpha**(2*n)*det(T)**2*perm(p)
        print(f'Noncommuting n={n}: full sign average = Gram matching sum; top coefficient = scaled permanent.')
    n=2; p=[[F(1,3),F(2,3)],[F(3,8),F(5,8)]]
    ts=[F(i,4096) for i in range(1,2*n+2)]
    ys=[brute_value(family(p,t)[0]) for t in ts]
    assert interpolate_at(ts,ys,F(0))==brute_value(family(p)[0])
    print('Positive full-rank perturbation: exact interpolation recovers rank-two value.')
    # determinant-biased inverse identity, using independent principal minors
    aa,T,alpha=family(p,F(1,4096)); minors=[[r[1:] for r in a[1:]] for a in aa]
    s=F(0); denom=F(0)
    for signs in product((-1,1),repeat=len(aa)):
        M=add(eye(4),signed_matrix(aa,range(len(aa)),signs)); weight=det(M)
        # Independent solve via determinant replacement (Cramer's rule).
        rep=[r[:] for r in M]
        for i in range(4): rep[i][0]=F(i==0)
        s+=weight*(det(rep)/weight); denom+=weight
    assert s/denom==brute_value(minors)/brute_value(aa)
    print('Determinant-biased inverse: cofactor ratio agrees with explicit biased average.')
    # Necessary scales: exact star coefficient; exact one-direction polynomial.
    D=7; a=F(1,16); star=[]
    for i in range(1,D+1):
        b=zero(D+1); b[0][0]=b[i][i]=a; star.append(b)
    assert low_coeffs(star,2)[0]==[1,D*a*a,0]
    assert verify_roots(brute_coeffs([scale(eye(6),a)]),stats([scale(eye(6),a)])[1])==3
    print('Both root-bound scale examples checked; all finite checks passed.')

if __name__=='__main__': main()
