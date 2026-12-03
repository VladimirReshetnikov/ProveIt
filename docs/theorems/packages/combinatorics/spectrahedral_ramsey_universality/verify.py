#!/usr/bin/env python3
"""Finite exact checks for the frame compiler; not a proof of the theorem."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import isqrt
from realize import construct, parse_constraints, gram_frame, outer_sum, four_squares, normalize, quaternion_matrix

P=65521
assert all(P%d for d in range(2,isqrt(P)+1))


def mod(x):
    return x.numerator*pow(x.denominator,-1,P)%P


def sparse_rank(rows):
    """Exact rank over the prime field, using sparse row elimination."""
    pivots={}
    for row in rows:
        row={i:v%P for i,v in row.items() if v%P}
        while row:
            j=min(row)
            v=row[j]
            if j not in pivots:
                inv=pow(v,-1,P)
                pivots[j]={i:a*inv%P for i,a in row.items()}
                break
            for i,a in pivots[j].items():
                b=(row.get(i,0)-v*a)%P
                if b: row[i]=b
                elif i in row: del row[i]
    return len(pivots)


def rational_nullspace(rows,n):
    """Exact rational kernel basis for the small input constraint matrix."""
    a=[list(map(Q,row)) for row in rows]
    piv=[]
    r=0
    for c in range(n):
        j=next((j for j in range(r,len(a)) if a[j][c]),None)
        if j is None: continue
        a[r],a[j]=a[j],a[r]
        x=a[r][c]
        a[r]=[y/x for y in a[r]]
        for i in range(len(a)):
            if i!=r and a[i][c]:
                x=a[i][c]
                a[i]=[u-x*v for u,v in zip(a[i],a[r])]
        piv.append(c); r+=1
    ans=[]
    for j in range(n):
        if j not in piv:
            v=[Q(0)]*n; v[j]=Q(1)
            for i,c in enumerate(piv): v[c]=-a[i][j]
            ans.append(v)
    return ans


def quadratic_row(x,cols):
    supp=[(i,v) for i,v in enumerate(x) if v]
    return {cols[(i,j)]: (1 if i==j else 2)*u*v
            for p,(i,u) in enumerate(supp) for j,v in supp[p:]}


def subtract(x,y):
    z=dict(x)
    for i,v in y.items():
        z[i]=z.get(i,Q(0))-v
    return {i:v for i,v in z.items() if v}


def check(k, constraints, name):
    X,meta=construct(k,constraints)
    A=parse_constraints(k,constraints)
    d=meta['dimension']; b=meta['blocks']
    small=list(combinations_with_replacement(range(k),2))
    big=list(combinations_with_replacement(range(d),2))
    cols={ij:l for l,ij in enumerate(big)}
    ns=rational_nullspace([[(1 if i==j else 2)*S[i][j] for i,j in small] for S in A],len(small))
    # Use one representative per antipodal pair (quadratic values coincide).
    Y=[x for x in X if next(v for v in x if v)>0]
    assert 2*len(Y)==len(X)
    base=quadratic_row(Y[0],cols)
    # Exact rational upper bound: every expected block-diagonal kernel vector
    # annihilates every point-equation row. These vectors are independent.
    lifted=[]
    for v in ns:
        m={}
        for j in range(b):
            for (i,l),a in zip(small,v):
                if a: m[cols[(j*k+i,j*k+l)]]=a
        lifted.append(m)
    def rows():
        for x in Y[1:]:
            row=subtract(quadratic_row(x,cols),base)
            for v in lifted:
                assert sum((a*v.get(i,0) for i,a in row.items()),Q(0))==0
            yield {i:mod(v) for i,v in row.items()}
    rank=sparse_rank(rows())
    expected=len(big)-len(ns)
    assert rank==expected, (rank,expected)
    # Rational rank >= modular rank; upper bound checked exactly above.
    span_rank=sparse_rank(({i:mod(v) for i,v in enumerate(x) if v} for x in Y))
    assert span_rank==d
    print(f'{name}: k={k}, d={d}, |X|={len(X)}, rank={rank}/{len(big)}, kernel dim={len(ns)}, span={span_rank}',flush=True)
    return meta,len(X),len(ns)


def main():
    for n in range(0,501):
        v=four_squares(n)
        assert sum(a*a for a in v)==n
    print('Four-square decomposition verified for integers 0..500.',flush=True)
    H=[[Q(3,2),Q(1,3)],[Q(1,3),Q(4,5)]]
    assert outer_sum(gram_frame(H),2)==H
    print('Non-diagonal rational LDL/Gram identity verified.',flush=True)
    check(1,[],'Ray')
    check(2,[], 'Full PSD_2')
    check(2,[[[1,0],[0,-1]]], 'Equal diagonal PSD_2')
    check(2,[[[0,'1/2'],['1/2',0]],[[1,0],[0,-1]]], 'One-dimensional diagonal slice')
    check(3,[[[1,0,0],[0,-1,0],[0,0,0]],[[1,0,0],[0,0,0],[0,0,-1]]], 'Elliptope cone')
    # Offdiagonal measurement and rational coefficients simultaneously.
    check(3,[[[1,'1/2',0],['1/2',-1,0],[0,0,0]],[[0,0,'-1/3'],[0,0,0],['-1/3',0,0]]], 'Non-diagonal rational section')
    X,_=construct(2,[])
    Y,C,M=normalize(X,2,[[2,'1/3'],['1/3',1]],[])
    print(f'Rational quaternion normalization: {len(Y)} distinct unit-sphere points; exact invertible Gram factor in dimension {len(C)}.',flush=True)
    print('All exact finite checks passed. Modular lower bounds plus rational kernel witnesses certify the displayed ranks.')

if __name__=='__main__':
    main()
