#!/usr/bin/env python3
"""Exact-rational prototype for a finite counterexample to Dirichlet GRH.

No floats are used in acceptance. This is a reference algorithm, not a PRA
formalization, not a practical large-height zero finder. See report.tex.
"""
from fractions import Fraction as Q
from math import gcd, isqrt
from functools import lru_cache

ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))
def c(x, y=0): return (Q(x), Q(y))
def add(a,b): return (a[0]+b[0], a[1]+b[1])
def neg(a): return (-a[0],-a[1])
def sub(a,b): return add(a,neg(b))
def mul(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def scale(a,t): return (a[0]*t,a[1]*t)
def l1(a): return abs(a[0])+abs(a[1])
def linf(a): return max(abs(a[0]),abs(a[1]))
def ceil(x): return -((-x.numerator)//x.denominator)

def dyadic(a, eps):
    """Round each coordinate down; L1 error <= eps."""
    bits = max(0,ceil(Q(2)/eps).bit_length())
    d=1<<bits
    return tuple(Q((x*d).numerator//(x*d).denominator,d) for x in a)

@lru_cache(None)
def log_int(n, eps):
    """Nonnegative rational lower approximation, error <= eps."""
    assert n>=1 and eps>0
    k=n.bit_length()-1
    r=Q(n,1<<k)
    j=max(1,ceil(Q(k+1)/eps).bit_length())
    def atanh2(t):
        return 2*sum((t**(2*i+1)/ (2*i+1) for i in range(j)),Q(0))
    return k*atanh2(Q(1,3))+atanh2((r-1)/(r+1))

@lru_cache(None)
def pi_approx(eps):
    """Machin formula; absolute error <= eps."""
    j=max(1,ceil(Q(20)/eps).bit_length())
    def atan(x):
        return sum(((-1)**i*x**(2*i+1)/(2*i+1) for i in range(j)),Q(0))
    return 16*atan(Q(1,5))-4*atan(Q(1,239))

def exp_approx(z, eps):
    """Complex exponential; Euclidean error <= eps, using a bounded loop.

    U bounds |z|. After term 2U ratios are <= 1/2; at that point
    the term is <= U**(2U). The cap below is more than sufficient.
    """
    assert eps>0
    u=max(1,ceil(l1(z)))
    cap=2*u+ceil(Q(8*u**(2*u))/eps).bit_length()+2
    s=ONE; term=ONE; bound=Q(1)
    for k in range(1,cap+1):
        term=scale(mul(term,z),Q(1,k)); s=add(s,term)
        bound=bound*u/k
        if k>=2*u and 2*bound*u/(k+1)<=eps/2:
            return dyadic(s,eps/2)
    # The geometric estimate proves this branch unreachable for valid inputs.
    raise ArithmeticError('Taylor bound failed')

def n_pow_minus_s(n,s,eps):
    m=max(Q(1),l1(s)); a=log_int(n,eps/(2*m))
    return exp_approx(scale(neg(s),a),eps/2)

def root(k,h,eps):
    if k==0: return ONE
    p=pi_approx(eps/4)
    return exp_approx(c(0,2*p*k/h),eps/2)

def phi(q): return sum(gcd(a,q)==1 for a in range(q))

def valid_character(q, table):
    if q<1 or len(table)!=q: return False
    h=phi(q)
    for a,v in enumerate(table):
        if gcd(a,q)==1:
            if not 0<=v<h: return False
        elif v!=-1: return False
    if table[1%q]!=0: return False
    return all(table[(a*b)%q]==(table[a]+table[b])%h
               for a in range(q) for b in range(q)
               if table[a]>=0 and table[b]>=0)

def principal(table): return all(k in (-1,0) for k in table)

def m_bound(s): return max(Q(1),l1(s),l1(sub(s,ONE)))

def evaluate(q,table,s,N,eta):
    """Return (w, E) with |w-F_chi(s)| <= E, sigma >= 1/2.
    F_chi=L for nonprincipal, (s-1)L for principal; F_chi(1)=phi(q)/q
    in the latter case. N must be a positive multiple of q.
    """
    assert valid_character(q,table) and s[0]>=Q(1,2)
    assert N>=1 and N%q==0 and 0<eta<=1
    M=m_bound(s); h=phi(q); t=eta/((3*M+1)*N)
    coeff={k:root(k,h,t) for k in set(table) if k>=0}
    S=ZERO
    for n in range(1,N+1):
        k=table[n%q]
        if k>=0: S=add(S,mul(coeff[k],n_pow_minus_s(n,s,t)))
    # N**(-sigma) <= 1/floor(sqrt(N)); sharpen for sigma >= 1.
    decay=Q(1,N if s[0]>=1 else isqrt(N))
    if principal(table):
        w=add(mul(sub(s,ONE),S),scale(n_pow_minus_s(N,s,t),Q(h*N,q)))
        tail=4*q*M*M*decay
    else:
        w=S; tail=4*q*M*decay
    return w,eta+tail

def boundary(rect,k):
    a,b,u,v=rect
    corners=[c(a,u),c(b,u),c(b,v),c(a,v)]
    return [add(x,scale(sub(y,x),Q(j,k)))
            for x,y in zip(corners,corners[1:]+corners[:1]) for j in range(k)]

def derivative_bound(q,rect):
    M=max(m_bound(z) for z in boundary(rect,1))
    return 1+8*q*M+8*q*M*M

def polygon_winding(ws):
    """Signed crossing count of positive real ray, using half-open edges.
    Precondition: no edge passes through 0. Horizontal edges do not count.
    """
    count=0
    for (x,y),(u,v) in zip(ws,ws[1:]+ws[:1]):
        if y<=0<v or v<=0<y:
            xr=(x*v-u*y)/(v-y)
            if xr>0: count+=1 if y<=0<v else -1
    return count

def checked_winding(zs,values,D):
    """Generic contour checker for a function with derivative bound D.
    values = [(w,E),...], certified Euclidean sample errors.
    Returns None on insufficient separation, otherwise winding number.
    """
    if len(zs)<4 or len(zs)!=len(values) or D<0 or any(E<0 for _,E in values):
        return None
    for i,z in enumerate(zs):
        j=(i+1)%len(zs); w,E=values[i]; _,E2=values[j]
        if linf(w)<=D*l1(sub(zs[j],z))+E+E2: return None
    return polygon_winding([w for w,E in values])

def certificate_winding(q,table,rect,k,N,eta):
    """Invalid/insufficient certificate -> None. Otherwise exact winding.
    All inputs are finite rational/integer data; no analytic oracle.
    """
    a,b,u,v=rect
    if not(valid_character(q,table) and Q(1,2)<a<b and u<v and k>=1
           and N>=1 and N%q==0 and 0<eta<=1): return None
    zs=boundary(rect,k)
    vals=[evaluate(q,table,z,N,eta) for z in zs]
    return checked_winding(zs,vals,derivative_bound(q,rect))

def bad(q,table,rect,k,N,eta):
    w=certificate_winding(q,table,rect,k,N,eta)
    return w is not None and w>0

if __name__=='__main__':
    # Exact values of finite truncations: not assertions about GRH.
    for q,tab,s,N in [(1,[0],c(2),8),(4,[-1,0,-1,1],c(1),16),
                       (5,[-1,0,1,3,2],c(1),10)]:
        eta=Q(1,64); w,E=evaluate(q,tab,s,N,eta)
        if q==1: exact=c(sum((Q(1,n*n) for n in range(1,N+1)),Q(0))+Q(1,N))
        elif q==4: exact=c(sum((Q(1 if n%4==1 else -1,n) for n in range(1,N+1,2)),Q(0)))
        else:
            roots=[ONE,c(0,1),c(-1),c(0,-1)]; exact=ZERO
            for n in range(1,N+1):
                if tab[n%q]>=0: exact=add(exact,scale(roots[tab[n%q]],Q(1,n)))
        assert l1(sub(w,exact))<=eta  # stronger than required for these examples
        print('truncation test q=%d: PASS'%q)
    rect=(Q(1),Q(3),Q(-1),Q(1)); zs=boundary(rect,8)
    # Toy functions, not Dirichlet L-functions. Exercise winding/homotopy logic.
    for label,func,want in [('one zero',lambda z:sub(z,c(2)),1),
                            ('no zero',lambda z:sub(z,c(5)),0)]:
        assert checked_winding(zs,[(func(z),Q(0)) for z in zs],Q(1))==want
        print('toy contour %s: PASS'%label)
    assert checked_winding(zs,[(sub(z,c(2)),Q(10)) for z in zs],Q(1)) is None
    print('insufficient margin: PASS')
    assert not bad(1,[0],(Q(1),Q(2),Q(0),Q(1)),1,1,Q(1))
    print('coarse actual L contour rejected: PASS (no conclusion about zeros)')
