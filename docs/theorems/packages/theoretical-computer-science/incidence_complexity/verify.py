#!/usr/bin/env python3
"""Exact finite checks for the incidence-algebra reductions and numeric bounds.
No implementation of the assumed fast matrix-multiplication algorithms.
All certificate comparisons use fractions or integers, not floating point.
"""
from fractions import Fraction as Q
from math import isqrt
from itertools import product
from random import Random

SCALE = 10**15

def round_bounds(x):
    lo = (x.numerator*SCALE)//x.denominator
    return Q(lo,SCALE), Q(lo+1,SCALE)

def sqrt_bounds(x):
    z = isqrt(x.numerator*SCALE**2//x.denominator)
    return Q(z,SCALE), Q(z+1,SCALE)

def ln2_bounds(m=25):
    q = Q(1,3)
    s = 2*sum((q**(2*j+1)/ (2*j+1) for j in range(m)), Q(0))
    tail = 2*q**(2*m+1)/((2*m+1)*(1-q*q))
    return round_bounds(s)[0], round_bounds(s+tail)[1]

LNLO,LNHI = ln2_bounds()

def exp_bounds(x, m=32):
    assert 0 <= x < 3
    t = Q(1); s = t
    for j in range(1,m+1):
        t = t*x/j
        s += t
    tail = (t*x/(m+1))/(1-x/(m+2))
    return round_bounds(s)[0],round_bounds(s+tail)[1]

def pow2_bounds(xlo,xhi=None):
    if xhi is None: xhi=xlo
    return exp_bounds(LNLO*xlo)[0],exp_bounds(LNHI*xhi)[1]

def A_bounds(r):
    slo,shi = sqrt_bounds(1-r)
    return pow2_bounds(Q(3,2)+slo/2,Q(3,2)+shi/2)

def B_bounds(r):
    lo,hi = pow2_bounds(r)
    return 2+lo,2+hi

def derivative_ratio_bounds(r):
    s0,s1 = sqrt_bounds(1-r)
    x0,x1 = pow2_bounds(r)
    return 4*s0*x0/(2+x0),4*s1*x1/(2+x1)

def decimal_str(x, digits=12, upper=False):
    # Display with directed rounding; never used in comparisons.
    z, rem = divmod(x.numerator*10**digits, x.denominator)
    if upper and rem: z += 1
    return f'{z//10**digits}.{z%10**digits:0{digits}d}'

def cert():
    assert LNLO>Q(69,100) and LNHI<Q(7,10)
    # Root of A(r)=B(r), precise enough for the stated decimal.
    l,h = Q(6029115,10**7),Q(6029117,10**7)
    assert A_bounds(l)[0] > B_bounds(l)[1]
    assert A_bounds(h)[1] < B_bounds(h)[0]
    c0,c1 = B_bounds(l)[0],B_bounds(h)[1]
    assert Q(3518778,10**6)<c0<c1<Q(3518779,10**6)
    assert c0>2+sqrt_bounds(Q(2))[1]
    print('Envelope root bracket:', l, h)
    print('Envelope value interval:',decimal_str(c0),decimal_str(c1,upper=True))
    # Fixed 13/25 mixed decomposition: unique maximum on [0,.9].
    l,h = Q(6077,10000),Q(6078,10000)
    assert derivative_ratio_bounds(l)[0]>Q(13,12)
    assert derivative_ratio_bounds(h)[1]<Q(13,12)
    target = Q(3519,1000)
    peak_A, peak_B = A_bounds(l)[1], B_bounds(h)[1]
    assert peak_A**13*peak_B**12 < target**25
    print('Mixed decomposition stationary-point bracket:',l,h)
    # Analytic cosh-bound on [.9,1], enclosed on ten intervals.
    for i in range(90,100):
        l,h = Q(i,100),Q(i+1,100)
        s_hi=sqrt_bounds(1-l)[1]; s_lo=sqrt_bounds(1-h)[0]
        coef=max(Q(0),LNHI**2/2-LNLO*s_lo/h)
        a_hi=exp_bounds(LNHI*(Q(3,2)+s_hi/2)+coef*h*h/4)[1]
        b_hi=B_bounds(h)[1]
        assert a_hi**13*b_hi**12 < target**25
    print('Mixed envelope: all 11 exact rational inequalities certify < 3.519')

# Ordered bit triples (s,t,u), indexed 0,1,2,3.
TRIPLES=((0,0,0),(0,0,1),(0,1,1),(1,1,1))
SPLIT_A=((0,1),(2,3)) # U varies or S varies
SPLIT_B=((1,2),(0,),(3,)) # T varies or singleton

def interval_keys(n):
    return [(s,u) for s in range(1<<n) for u in range(1<<n) if s&u==s]

def naive(n,f,g,mod=None):
    h={k:0 for k in interval_keys(n)}
    for s,u in h:
        for t in range(1<<n):
            if s&t==s and t&u==t:
                h[s,u]+=f[s,t]*g[t,u]
        if mod: h[s,u]%=mod
    return h

def box_lists(box):
    # Cartesian sets of independently varying S,T,U bits.
    sets=[]
    for j in range(3):
        choices=[sorted({TRIPLES[i][j] for i in group}) for group in box]
        sets.append([sum(b<<i for i,b in enumerate(bits)) for bits in product(*choices)])
    return sets

def mixed(n,f,g,k=None,mod=None):
    if k is None:k=13*n//25
    h={key:0 for key in interval_keys(n)}
    term_count=0
    for box in product(*([SPLIT_A]*k+[SPLIT_B]*(n-k))):
        ss,ts,us=box_lists(box)
        term_count+=len(ss)*len(ts)*len(us)
        # Naive rectangular backend, with precisely the packing/unpacking
        # of the theoretical fast algorithm.
        for s,u in product(ss,us):
            h[s,u]+=sum(f[s,t]*g[t,u] for t in ts)
            if mod:h[s,u]%=mod
    assert term_count==4**n
    return h

def general_poset_checks(rng):
    count=0
    for left_n,right_n in [(1,1),(2,2),(2,3),(3,3)]:
        L=range(left_n); R=range(left_n,left_n+right_n)
        for _ in range(20):
            edges={(i,j) for i in L for j in R if rng.randrange(2)}
            vertices=list(L)+list(R)
            triples={(v,v,v) for v in vertices}|{(i,i,j) for i,j in edges}|{(i,j,j) for i,j in edges}
            # Actual partitions used in theorem, verify disjointness/union.
            middles=[{(i,i,i)}|{(i,i,j) for a,j in edges if a==i} for i in L]
            middles += [{(j,j,j)}|{(i,j,j) for i,b in edges if b==j} for j in R]
            outputs=[{(v,v,v) for v in vertices}] + [{(i,i,j),(i,j,j)} for i,j in edges]
            for p in [middles,outputs]:
                assert set.union(*p)==triples
                assert sum(map(len,p))==len(triples)
            # Each output support is a matching; each monomial has unique output.
            supports={}
            for s,t,u in triples:
                supports.setdefault((s,u),[]).append(((s,t),(t,u)))
            assert sum(map(len,supports.values()))==len(triples)
            allpairs=set()
            for pairs in supports.values():
                assert len(set(a for a,b in pairs))==len(pairs)==len(set(b for a,b in pairs))
                for pair in pairs: assert pair not in allpairs; allpairs.add(pair)
            count+=1
    return count

def arms_checks(rng):
    count=0
    for _ in range(2000):
        a,b,c=(Q(rng.randrange(0,31),30) for _ in range(3))
        if a+b+c==0:continue
        eta=0 if not a*b*c else 1/(1/a+1/b+1/c)
        d=a+b+c-eta
        a,b,c=a/d,b/d,c/d
        p,q,r=a+b,a+c,b+c
        assert 0<=p<=1 and 0<=q<=1 and 0<=r<=1
        if r:
            t=(b-c)/2
            # Exact squared consequence, valid without numerical square roots.
            if p+q>=1:
                assert (p+q-1)**2<=(1-r)*(1-4*t*t/r)
            u=abs(b-c)/r
            p,q=max(p,q),min(p,q)
            assert p<=1-r*(1-u)**2/4
            assert q<=1-r*(1+u)**2/4
        count+=1
    return count

def main():
    cert()
    rng=Random(20261202)
    tests=0
    for n in range(0,6):
        keys=interval_keys(n)
        assert len(keys)==3**n
        for _ in range(4):
            f={k:rng.randrange(-8,9) for k in keys};g={k:rng.randrange(-8,9) for k in keys}
            for mod in (None,2,3,5):
                expected=naive(n,f,g,mod)
                for k in range(n+1):
                    assert mixed(n,f,g,k,mod)==expected
                    tests+=1
    print('Integer / prime-field mixed-box comparisons:',tests)
    print('Height-two support and decomposition checks:',general_poset_checks(rng))
    print('Rational curved-simplex inequality checks:',arms_checks(rng))
    print('All checks passed. Fast upstream schemes were not implemented or benchmarked.')

if __name__=='__main__': main()
