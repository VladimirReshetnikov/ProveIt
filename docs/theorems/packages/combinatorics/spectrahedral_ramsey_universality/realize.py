#!/usr/bin/env python3
"""Exact rational frame compiler for spectrahedral Ramsey metrics.

Input JSON: {"k": k, "constraints": [A1,...,Ah]} with symmetric rational
matrices (integers or strings, e.g. "-1/3"). A strict positive-definite
solution is a hypothesis of the cone realization, not checked here.
The four-square search is exact but is not claimed polynomial in bit length.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt
import argparse
import json


def outer_sum(vs, k):
    return [[sum((v[i]*v[j] for v in vs), Q(0)) for j in range(k)] for i in range(k)]


def four_squares(n):
    """Return integers a,b,c,d with squares summing to nonnegative n."""
    assert n >= 0
    r = isqrt(n)
    if r*r == n:
        return (r, 0, 0, 0)
    sums = {}
    for a in range(r+1):
        for b in range(min(a, isqrt(n-a*a))+1):
            s = a*a+b*b
            if n-s in sums:
                c, d = sums[n-s]
                return a,b,c,d
            sums.setdefault(s, (a,b))
    # If the two complementary sums coincide, the loop may have inserted
    # the first occurrence only after checking it; explicitly test this.
    for s, (a,b) in sums.items():
        if n-s in sums:
            c,d = sums[n-s]
            return a,b,c,d
    raise ArithmeticError('four-square theorem violated')


def rational_squares(x):
    assert x > 0
    a,b = x.numerator, x.denominator
    return [Q(v,b) for v in four_squares(a*b)]


def ldl(H):
    """Rational positive-definite LDL^T."""
    k = len(H)
    L = [[Q(i == j) for j in range(k)] for i in range(k)]
    D = []
    for j in range(k):
        p = H[j][j] - sum((L[j][l]**2 * D[l] for l in range(j)), Q(0))
        if p <= 0:
            raise ValueError('Gram matrix not positive definite')
        D.append(p)
        for i in range(j+1,k):
            L[i][j] = (H[i][j] - sum((L[i][l]*L[j][l]*D[l] for l in range(j)), Q(0)))/p
    return L,D


def gram_frame(H):
    """Rational LDL^T followed by Lagrange four squares, at most 4k vectors."""
    k=len(H)
    L,D=ldl(H)
    vs = [tuple(s*L[i][j] for i in range(k))
          for j in range(k) for s in rational_squares(D[j]) if s]
    assert len(vs) <= 4*k
    assert outer_sum(vs,k) == H
    return vs


def standard_basis(k):
    return [tuple(Q(i==j) for i in range(k)) for j in range(k)]


def neg(v):
    return tuple(-x for x in v)


def flatten(frame):
    return tuple(x for v in frame for x in v)


def place(multiset, fixed):
    """Fill specified slots and then distribute the remaining multiset in order."""
    rest = list(multiset)
    frame = [None]*len(rest)
    for i,v in fixed.items():
        rest.remove(v)
        frame[i] = v
    it = iter(rest)
    return [next(it) if v is None else v for v in frame]


def parse_constraints(k, data):
    if k < 1:
        raise ValueError('k must be positive')
    out=[]
    for A in data:
        if len(A)!=k or any(len(r)!=k for r in A):
            raise ValueError('constraint has wrong dimensions')
        A=[[Q(v) for v in row] for row in A]
        if any(A[i][j]!=A[j][i] for i in range(k) for j in range(k)):
            raise ValueError('constraint not symmetric')
        out.append(A)
    return out


def construct(k, constraints):
    """Return points, with exact fractions and sorted lexicographically."""
    A = parse_constraints(k, constraints)
    B = 4*k
    es = standard_basis(k)
    z = (Q(0),)*k
    standard = [v for e in es for v in (e,e)] + [z]*(B-2*k)
    base_gram=[[Q(2*(i==j)) for j in range(k)] for i in range(k)]
    assert outer_sum(standard,k)==base_gram
    X=set()
    def add(frame):
        x=flatten(frame)
        X.add(x)
        X.add(neg(x))
    # Cross-block entries: every pair of slots and every pair of basis vectors.
    for j,l in combinations(range(B),2):
        for u,v in product(es,repeat=2):
            f=place(standard,{j:u,l:v})
            for a,b in product((1,-1),repeat=2):
                g=list(f)
                g[j]=u if a==1 else neg(u)
                g[l]=v if b==1 else neg(v)
                add(g)
    # All diagonal blocks coincide: compare v against zero in slots 0,j.
    frames=[(e,standard) for e in es]
    for i,l in combinations(range(k),2):
        u=tuple(a+b for a,b in zip(es[i],es[l]))
        v=tuple(a-b for a,b in zip(es[i],es[l]))
        f=[e for j,e in enumerate(es) if j not in (i,l) for _ in range(2)] + [u,v]
        f += [z]*(B-len(f))
        assert outer_sum(f,k)==base_gram
        frames.append((u,f))
    for j in range(1,B):
        for v,f in frames:
            g=place(f,{0:z,j:v})
            add(g)
            g=list(g)
            g[0],g[j]=g[j],g[0]
            add(g)
    # Each additional frame imposes exactly tr(M A)=0.
    deltas=[]
    for S in A:
        eps=1/(1+sum((abs(v) for row in S for v in row),Q(0)))
        H=[[Q(2*(i==j))+eps*S[i][j] for j in range(k)] for i in range(k)]
        f=gram_frame(H)
        f += [z]*(B-len(f))
        add(f)
        deltas.append(eps)
    bound=8*(B*(B-1)//2)*k*k+4*(B-1)*(k*(k+1)//2)+2*len(A)
    assert len(X)<=bound
    assert all(any(x) and neg(x) in X for x in X)
    return sorted(X), {'k':k,'blocks':B,'dimension':k*B,'point_bound':bound,
                       'deltas':[str(v) for v in deltas]}



def quaternion_matrix(a,b,c,d):
    return [[a,-b,-c,-d],[b,a,-d,c],[c,d,a,-b],[d,-c,b,a]]


def normalize(points,k,metric,constraints):
    """Use a supplied rational strictly feasible metric to put X on S^(D-1).

    The linear map is rational and invertible, using four identical blocks
    and the quaternion four-square identity. The metric is trace-normalized.
    """
    M=parse_constraints(k,[metric])[0]
    ldl(M)  # exact positive-definiteness test
    A=parse_constraints(k,constraints)
    if any(sum(M[i][j]*S[i][j] for i in range(k) for j in range(k)) for S in A):
        raise ValueError('supplied normalization metric violates constraints')
    t=2*sum(M[i][i] for i in range(k))
    M=[[x/t for x in row] for row in M]
    L,D=ldl(M)
    B=4*k
    qs=[quaternion_matrix(*rational_squares(v)) for v in D]
    # Construct C with C^T C=diag(M,...,M). First apply L^T in each
    # block, then act on four corresponding coordinates at a time.
    n=B*k
    C=[[Q(0) for _ in range(n)] for _ in range(n)]
    for g in range(0,B,4):
        for i in range(k):
            H=qs[i]
            for a in range(4):
                for b in range(4):
                    for j in range(k):
                        C[(g+a)*k+i][(g+b)*k+j]=H[a][b]*L[j][i]
    # Exact Gram identity, sufficient also for invertibility.
    for i in range(n):
        for j in range(n):
            expected=M[i%k][j%k] if i//k==j//k else Q(0)
            assert sum(row[i]*row[j] for row in C)==expected
    supports=[[(j,a) for j,a in enumerate(row) if a] for row in C]
    def apply(x):
        return tuple(sum((a*x[j] for j,a in row),Q(0)) for row in supports)
    Y=sorted(apply(x) for x in points)
    assert len(set(Y))==len(points)
    assert all(sum(v*v for v in y)==1 for y in Y)
    return Y,C,M


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',help='JSON with k and constraints')
    p.add_argument('-o','--output',required=True,help='output exact rational JSON')
    p.add_argument('--normalize',action='store_true',help='use input metric to produce rational unit-sphere points')
    args=p.parse_args()
    with open(args.input) as f:
        data=json.load(f)
    points,meta=construct(data['k'],data['constraints'])
    if args.normalize:
        points,C,M=normalize(points,data['k'],data['metric'],data['constraints'])
        meta['normalization_factor']=[[str(v) for v in row] for row in C]
        meta['normalized_metric']=[[str(v) for v in row] for row in M]
    with open(args.output,'w') as f:
        json.dump({**meta,'point_count':len(points),'points':[[str(v) for v in x] for x in points]},f,indent=2)
        f.write('\n')
    print(f"Generated {len(points)} points in dimension {meta['dimension']} (bound {meta['point_bound']}).")
    print('Strict feasibility is a hypothesis; this compiler does not solve the input SDP.')

if __name__=='__main__':
    main()
