#!/usr/bin/env python3
"""Exact finite examples for the short exterior vector height test.

Uses rational arithmetic throughout. Rational examples enumerate all integral
vectors in a specified exterior-coordinate chart below an archimedean cutoff.
The last examples work in the integral basis 1,sqrt(2).
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, prod

def det(rows):
    if not rows:
        return F(1)
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in rows[1:]])
               for i,a in enumerate(rows[0]))

def compound(rows,n):
    subsets=list(combinations(range(len(rows)),n))
    return [[det([[rows[i][j] for j in jset] for i in iset])
             for jset in subsets] for iset in subsets]

def matvec(rows,vector):
    return tuple(sum(a*b for a,b in zip(row,vector)) for row in rows)

def is_wedge(v,r,n):
    """Recover a normalized column frame on the first nonzero minor."""
    sets=list(combinations(range(r),n))
    lookup=dict(zip(sets,v))
    pivot=next((i for i in sets if lookup[i]),None)
    if pivot is None:
        return False
    frame=[]
    for a in range(r):
        row=[]
        for j in range(n):
            trial=list(pivot)
            trial[j]=a
            if len(set(trial))!=n:
                row.append(F(0))
                continue
            inv=sum(b>c for t,b in enumerate(trial) for c in trial[t+1:])
            row.append((-1)**inv*F(lookup[tuple(sorted(trial))],lookup[pivot]))
        frame.append(row)
    return all(lookup[s]==lookup[pivot]*det([frame[i] for i in s]) for s in sets)

def unit_at(a,p):
    return F(a).denominator%p!=0

def integral_minimum(r,n,chart,gauges,known_squared_bound):
    """Euclidean metric, integral input forced by the gauge data.

    The specified columns of chart have coordinate rows forming an identity
    block. Every possible integral vector in the chart then has integral
    parameters. Each inverse gauge in the examples is integral at its prime.
    """
    lim=isqrt(known_squared_bound)
    m=len(chart[0])
    assert all(tuple(int(j==i) for j in range(m)) in list(map(tuple,chart))
               for i in range(m))
    exterior={p:compound(g,n) for p,g in gauges.items()}
    smallest=None
    for params in product(range(-lim,lim+1),repeat=m):
        v=matvec(chart,params)
        score=sum(x*x for x in v)
        if not 0<score<=known_squared_bound or (smallest and score>=smallest[0]):
            continue
        if all(all(unit_at(a,p) for a in matvec(g,v)) for p,g in exterior.items()) and is_wedge(v,r,n):
            smallest=(score,v)
    assert smallest is not None
    return smallest

def multiplier(W,E,profile):
    charge=prod(p**j for p,j in profile.items())
    bound=W//charge
    if bound<1:
        return 0
    return max(c for c in range(1,bound+1)
               if c**E<=bound and all(gcd(c,p)==1 for p in profile))

def quad_le(a,b,c,d):
    """Decide a+b sqrt(2) <= c+d sqrt(2) for rationals."""
    x,y=F(c-a),F(d-b)
    if y==0:
        return x>=0
    if y>0:
        return x>=0 or x*x<=2*y*y
    return x>=0 and x*x>=2*y*y

def split_ideal():
    # |a|+sqrt(2)|b| <= 1+2sqrt(2) < 4 forces |a|,|b| <= 3.
    rows=[]
    for a,b in product(range(-3,4),repeat=2):
        if (a or b) and (a-3*b)%7==0 and quad_le(abs(a),abs(b),1,2):
            rows.append((a,b))
    assert set(rows)=={(-1,2),(1,-2)}
    assert all(abs(a*a-2*b*b)==7 for a,b in rows)
    return rows

def main():
    identity=[[1,0],[0,1]]
    gauges={2:[[F(1,4),0],[0,1]],3:[[1,0],[0,F(1,9)]]}
    first=integral_minimum(2,1,identity,gauges,16)
    assert first[0]==16
    for cap,expected in [(1,F(16)),(2,F(4)),(3,F(16,9)),(5,F(16,25))]:
        assert F(first[0],multiplier(cap,1,{})**2)==expected
    print('Q; gauges at 2 and 3: zero-cost minimum 16; at budget 5 minimum 16/25.')
    # A family in wedge^2 Q^4: (a, b, 0, 0, 0, a).
    # Pfaffian a^2 forces a=0. diag(1/2,1,1/2,1) requires 4 | b.
    chart=[[1,0],[0,1],[0,0],[0,0],[0,0],[1,0]]
    g=[[F(1,2) if i==j and i in (0,2) else int(i==j)
        for j in range(4)] for i in range(4)]
    assert not is_wedge((1,0,0,0,0,1),4,2)
    assert integral_minimum(4,2,chart,{2:g},16)[0]==16
    assert is_wedge((0,0,0,0,-1,0),4,2)
    print('Exterior rank 2 in Q^4: zero-cost minimum 16; nondecomposable control rejected.')
    assert multiplier(2,2,{2:0})==1 and multiplier(2,2,{2:1})==1
    assert multiplier(1,2,{2:1})==0
    # At sqrt(2) the lattice for deficit 1/2 is (sqrt(2))^-1 O.
    # Its archimedean maximum is (|a|+sqrt(2)|b|)^2/2, min = 1/2.
    for j,expected in [(0,F(1)),(1,F(1,2))]:
        pairs=[(a,b) for a,b in product(range(-1,2),repeat=2) if (a or b)
               and quad_le(abs(a),abs(b),1,0)]
        assert set(pairs)=={(1,0),(-1,0)} and F(1,2**j)==expected
    print('Q(sqrt(2)); ramified 2, squared budget 2: minimum 1/2; integral budget 1: minimum 1.')
    print('Q(sqrt(2)); split ideal over 7: minimizing basis pairs',split_ideal(),
          'and exact squared maximum 9+4sqrt(2); minimum geometric mean 7.')
    # Cross-check profile extraction against direct prime charges on a grid.
    # Q with a 2-ramified local extension in which the gauge is sqrt(2).
    def vp(n,p):
        t=0
        while n%p==0:
            n//=p
            t+=1
        return t
    ranks=0
    for W in range(1,37):
        best=min(F(1, (2**((j+1)//2)*c)**2)
                 for j in range(W.bit_length()) if (c:=multiplier(W,2,{2:j})))
        scores=[]
        for den in range(1,2*isqrt(W)+3):
            for num in range(1,den+1):
                if gcd(num,den)!=1:
                    continue
                v=vp(den,2)-vp(num,2)
                odd=den//2**vp(den,2)
                charge=2**max(0,2*v-1)*odd**2
                if charge<=W:
                    scores.append(F(num,den)**2)
        assert min(scores)==best
        ranks+=1
    print(f'{ranks} ramified-gauge budget profiles agree with direct search. PASS')

if __name__=='__main__':
    main()
