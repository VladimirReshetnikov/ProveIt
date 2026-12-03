#!/usr/bin/env python3
"""Exact finite reference audit, not an implementation of fast matrix multiplication.

All field operations use Python int/Fraction. The skeleton algorithm never
forms the full product before extracting its actual columns and rows.
"""
from fractions import Fraction as F
from itertools import product
from random import Random


def matmul(a, b):
    assert a and b and len(a[0]) == len(b)
    return [[sum((x*y for x,y in zip(row,col)), F(0))
             for col in zip(*b)] for row in a]


def transpose(a):
    return [list(col) for col in zip(*a)]


def pick(a, I, J):
    return [[a[i][j] for j in J] for i in I]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def chain(a):
    v = a[0]
    for w in a[1:]:
        v = matmul(v,w)
    return v


def chain_right(a):
    v = a[-1]
    for w in reversed(a[:-1]):
        v = matmul(w,v)
    return v


def minus(a,b):
    return [[x-y for x,y in zip(u,v)] for u,v in zip(a,b)]


def plus(a,b):
    return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]


def negate(a):
    return [[-x for x in r] for r in a]


def rank_plain(a):
    """Independent conventional elimination oracle."""
    a = [[F(x) for x in r] for r in a]
    m, n = len(a), len(a[0])
    r = 0
    for j in range(n):
        piv = next((i for i in range(r,m) if a[i][j]), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        for i in range(r+1,m):
            t = a[i][j] / a[r][j]
            a[i] = [x-t*y for x,y in zip(a[i],a[r])]
        r += 1
        if r == m:
            break
    return r


def rank_reveal(x):
    """Recursive row-split algorithm in the manuscript; returns I,J,inverse."""
    m, n = len(x), len(x[0])
    if m == 1:
        for j,v in enumerate(x[0]):
            if v:
                return [0],[j],[[1/F(v)]]
        return [],[],[]
    top = m//2
    I,J,Bi = rank_reveal(x[:top])
    p = len(I)
    bot = x[top:]
    if p:
        D0 = pick(x,range(top,m),J)
        A0 = pick(x,I,range(n))
        y = minus(bot,matmul(matmul(D0,Bi),A0))
        assert all(not row[j] for row in y for j in J)
    else:
        y = bot
    I2,J2,Si = rank_reveal(y)
    I2 = [i+top for i in I2]
    assert not set(J).intersection(J2)
    if not I:
        return I2,J2,Si
    if not I2:
        return I,J,Bi
    C = pick(x,I,J2)
    D = pick(x,I2,J)
    X = matmul(Bi,C)
    Y = matmul(D,Bi)
    XS = matmul(X,Si)
    SY = matmul(Si,Y)
    tl = plus(Bi,matmul(XS,Y))
    tr,bl = negate(XS),negate(SY)
    inv = [u+v for u,v in zip(tl,tr)] + [u+v for u,v in zip(bl,Si)]
    return I+I2,J+J2,inv


def check_pivots(x,I,J,inv):
    q = rank_plain(x)
    assert len(I) == len(J) == q
    if q:
        a = pick(x,I,J)
        assert matmul(a,inv) == matmul(inv,a) == eye(q)
    else:
        assert not inv


def seed(factors,k):
    D = max(max(len(a),len(a[0])) for a in factors)
    U = 2+D+sum(x*x for a in factors for row in a for x in row)
    assert isinstance(U,int)
    return U**(k*(k+2+2*len(factors))+1)


def condenser(k,d,T):
    h = [[T**j for j in range(d)]]
    for i in range(1,k):
        row = [0]*i
        for j in range(i,d):
            assert h[-1][j] % T == 0
            row.append((j-i+1)*(h[-1][j]//T))
        h.append(row)
    return h


def skeleton(factors, cap=None):
    dims = [len(factors[0])] + [len(a[0]) for a in factors]
    limit = min(dims) if cap is None else min(cap,min(dims))
    k = 1
    tries = []
    while True:
        T = seed(factors,k)
        H = condenser(k,dims[0],T)
        L = chain([H]+factors)
        _,J,_ = rank_reveal(L)
        q = len(J)
        tries.append(k)
        if q < k or k == limit:
            break
        k = min(2*k,limit)
    if not q:
        return [],[],[],[],[],tries
    H2 = condenser(k,dims[-1],T)
    V = chain_right(factors+[transpose(H2)])
    _,I,_ = rank_reveal(transpose(V))
    assert len(I) == q
    C = chain_right(factors[:-1]+[pick(factors[-1],range(dims[-2]),J)])
    R = chain([pick(factors[0],I,range(dims[1]))]+factors[1:])
    M = pick(C,I,range(q))
    mi,mj,mi0 = rank_reveal(M)
    assert len(mi) == q
    # rank_reveal returns inverse of M[mi,mj]; unpermute it.
    inv = [[F(0)]*q for _ in range(q)]
    for i,j in product(range(q),repeat=2):
        inv[mj[i]][mi[j]] = mi0[i][j]
    return I,J,C,R,inv,tries


def check_chain(factors, check_all_seeds=True):
    dims = [len(factors[0])] + [len(a[0]) for a in factors]
    P = chain(factors)
    q = rank_plain(P)
    count=0
    if check_all_seeds:
        for k in range(1,min(dims)+1):
            T = seed(factors,k)
            H1,H2 = condenser(k,dims[0],T),condenser(k,dims[-1],T)
            L,V = chain([H1]+factors),chain_right(factors+[transpose(H2)])
            assert L == matmul(H1,P) and V == matmul(P,transpose(H2))
            assert rank_plain(L) == rank_plain(V) == min(k,q)
            count += 2
    for cap in (None,max(1,q)):
        I,J,C,R,inv,tries = skeleton(factors,cap)
        assert len(I) == len(J) == q
        assert tries[-1] <= 2*max(1,q)
        if q:
            assert C == pick(P,range(dims[0]),J)
            assert R == pick(P,I,range(dims[-1]))
            assert matmul(matmul(C,inv),R) == P
            assert matmul(pick(P,I,J),inv) == eye(q)
        else:
            assert all(not x for row in P for x in row)
        count += 1
    return count,q


def omega(u,v,w):
    x,y,z=sorted(map(F,(u,v,w)),reverse=True)
    if not z:
        return x+y
    return x+y+max(F(0),(x+y)*z-x*y)**2/(4*x*y*z)


def check_exponents():
    count=0
    for j in range(101):
        r=F(j,100)
        expected=F(2) if r<=F(1,2) else 1+r+1/(4*r)
        assert omega(1,1,r)==expected
        if F(1,2)<r<1:
            assert omega(1,r,r)<expected
        count+=1
    for j in range(1,41):
        b=F(j,10)
        for i in range(j+1):
            r=F(i,10)
            assert omega(b,r,r)==b+r+r*r/(4*b)
            for l in range(i+1):
                s=F(l,10)
                assert r-s+omega(b,s,s)<=omega(b,r,r)
                count+=1
    assert omega(3,1,1)==F(49,12)
    assert omega(3,3,1)==6
    return count+2


def main():
    rng=Random(20261202)
    def random_matrix(m,n):
        return [[rng.randrange(-3,4) for _ in range(n)] for _ in range(m)]
    pivot_tests=0
    for m,n in product(range(1,6),repeat=2):
        for t in range(8):
            x=random_matrix(m,n)
            if t%2 == 0:
                x[0]=[0]*n
            check_pivots(x,*rank_reveal(x))
            pivot_tests+=1
    cases=[]
    # Exhaustive pairs of 2x2 zero-one matrices.
    mats=[[list(v[:2]),list(v[2:])] for v in product(range(2),repeat=4)]
    cases.extend([a,b] for a,b in product(mats,repeat=2))
    # Arbitrary rectangular chains and artificially rank-bounded middle factors.
    for t in range(90):
        dims=[rng.randrange(1,6) for _ in range(rng.randrange(3,6))]
        aa=[random_matrix(m,n) for m,n in zip(dims,dims[1:])]
        if t%3==0:
            j=rng.randrange(len(aa))
            k=rng.randrange(1,min(dims[j],dims[j+1])+1)
            aa[j]=[[int(x) for x in row] for row in matmul(random_matrix(dims[j],k),random_matrix(k,dims[j+1]))]
        cases.append(aa)
    # Large signed integers, all-ones dense rank one, zero product, cancellation.
    cases.extend([
        [[[10**20,-10**20],[1,-1]],[[1,2],[1,2]]],
        [[[1]*5 for _ in range(4)],[[1]*3 for _ in range(5)]],
        [[[1,2],[2,4]],[[2,4],[-1,-2]]],
        [[[2,-1,3],[0,1,4]],[[1,-2],[3,0],[-1,2]],[[1,2,3],[4,5,6]]],
    ])
    checks=0; ranks={}
    for aa in cases:
        c,q=check_chain(aa)
        checks+=c;ranks[q]=ranks.get(q,0)+1
    # Rational input by denominator clearing and rescaling, independently.
    rational=[[[F(1,3),F(-2,7)],[F(4,5),F(1,2)]],[[F(5,6),F(3,4)],[F(-3,8),F(2,9)]]]
    scales=[]; integer=[]
    for a in rational:
        scale=1
        for row in a:
            for x in row:scale*=x.denominator
        scales.append(scale)
        integer.append([[int(x*scale) for x in row] for row in a])
    I,J,C,R,inv,_=skeleton(integer)
    scale=scales[0]*scales[1]
    assert [[x/scale for x in row] for row in matmul(matmul(C,inv),R)]==chain(rational)
    print('Rectangular pivot/inverse checks:',pivot_tests)
    print('Integer chains:',len(cases),'rank histogram:',dict(sorted(ranks.items())))
    print('Condenser-rank and reconstruction checks:',checks)
    print('Rational denominator-clearing check: passed')
    print('Exact rational exponent / level inequalities:',check_exponents())
    print('ALL CHECKS PASSED (reference arithmetic only; not asymptotic timing).')

if __name__=='__main__':
    main()
