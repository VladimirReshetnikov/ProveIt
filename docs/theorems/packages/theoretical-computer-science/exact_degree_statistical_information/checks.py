#!/usr/bin/env python3
"""Exact finite verification for the singleton-report family. Python 3 only."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, lcm


def report(xs):
    t, *z = xs
    targets = (-2, 0, 2, 4)
    i = targets.index(t + 2 if t < 4 else 2)
    passes = tuple(v == a for v, a in zip(z, targets))
    P = all(passes[j] for j in range(4) if j != i)
    B = all(passes)
    # Verify the cancellation formula pointwise.
    indicator = sum(int(t == s and all(passes[j] for j in range(4)
                                       if j != targets.index(s+2 if s<4 else 2)))
                    for s in range(-4, 5, 2)) - int(B)
    assert indicator == int(P and not B)
    if B:
        return ('B',)
    if P:
        return ('A',)
    return ('O', t, i, tuple(z[j] for j in range(4) if j != i))


def witness():
    vals = list(range(-4, 5, 2))
    counts = defaultdict(int)
    moments = defaultdict(int)
    squares = defaultdict(int)
    for xs in product(vals, repeat=5):
        w = 1
        for x in xs:
            w *= comb(4, (x+4)//2)
        label = report(xs)
        H = sum(xs)
        counts[label] += w
        moments[label] += w*H
        squares[label] += w*H*H
    N = 2**20
    assert sum(counts.values()) == N
    assert sum(moments.values()) == 0
    assert sum(squares.values()) == 20*N
    I = sum((Q(moments[y]**2, counts[y]*N) for y in counts), Q(0))
    A = ('A',)
    varA = Q(squares[A], counts[A])-Q(moments[A],counts[A])**2
    assert I == 16+Q(9,34816)
    assert Q(counts[A],N) == Q(17,2048)
    assert Q(moments[A],counts[A]) == Q(31,17)
    assert varA == 4-Q(9,289)
    print('Witness: 3125 block-sum tuples, weighted as 2^20 bit strings.')
    print('Number of nonempty report cells:',len(counts))
    print('P(A), E(H|A), Var(H|A):',Q(counts[A],N),Q(moments[A],counts[A]),varA)
    print('Fisher information:',I,'=',float(I),'gain:',I-16)
    # Top Fourier coefficient of B, the product of singleton tests.
    btop=Q(1)
    for a in (-2,0,2,4):
        k=(a+4)//2
        btop*=Q((-1)**(4-k)*comb(4,k),16)
    assert btop == Q(3,2048)  # two negative signs
    print('Degree-16 coefficient of B:', btop)
    # Verify the polynomial in the unnormalized Bernstein basis by counting
    # exceptional-cell strings on every Hamming layer, independently of formula.
    acount = defaultdict(int)
    for xs in product(vals, repeat=5):
        if report(xs) != ('A',):
            continue
        w = 1
        for x in xs:
            w *= comb(4, (x+4)//2)
        acount[(sum(xs)+20)//2] += w
    base = {9:616, 10:-96, 11:24}
    def elevate(r):
        return {j:sum(c*comb(r,j-i) for i,c in base.items() if 0<=j-i<=r)
                for j in range(17+r)}
    for r in range(4):
        assert elevate(r)[10+r] == -96+24*r < 0
    assert all(acount.get(j,0)==v for j,v in elevate(4).items())
    print('Forbidden coefficients at horizons 16--19:',
          [elevate(r)[10+r] for r in range(4)])
    print('All 21 Hamming layers at horizon 20 match the elevated polynomial.')


def search(limit=20):
    """Exhaust all distinct target sets and selectors with d(m+1)<=limit.

    Duplicate or unused targets cannot change positivity of the gain:
    only the positive Q prefactor changes. m=1 is excluded by proof.
    Use a common denominator for W, B, C; all comparisons exact.
    """
    count=0
    positive=[]
    for d in range(1,limit//3+1):
        v=list(range(-d,d+1,2))
        c=[comb(d,j) for j in range(d+1)]
        for m in range(2,min(d+1,limit//d-1)+1):
            best=Q(0)
            arg=None
            for ts in combinations(range(d+1),m):
                D=lcm(*(c[a] for a in ts))
                pre=[[(c[t]*(D//c[a]),v[t]-v[a]) for a in ts] for t in range(d+1)]
                prob=Q(1)
                for a in ts:
                    prob*=Q(c[a],2**d)
                for sel in product(range(m),repeat=d+1):
                    count+=1
                    W=B=C=0
                    for t,i in enumerate(sel):
                        w,e=pre[t][i]
                        W+=w; B+=w*e; C+=w*e*e
                    if W==D: # empty exceptional cell
                        continue
                    assert W>D
                    num=B*B-C*(W-D)
                    if num>0:
                        gain=prob*Q(num,D*(W-D))
                        if gain>best:
                            best=gain; arg=(tuple(v[a] for a in ts),tuple(v[ts[i]] for i in sel))
            print('d=%d m=%d N=%d best=%s'%(d,m,d*(m+1),best))
            if best>0: positive.append((d,m,best,arg))
    assert [(d,m,g) for d,m,g,_ in positive]==[(4,4,Q(9,34816))]
    print('Exact selector cases:',count)
    print('Positive maxima:',positive)


if __name__=='__main__':
    witness()
    search()
