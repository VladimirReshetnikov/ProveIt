#!/usr/bin/env python3
"""Exact finite checks and a constructive binary-row compiler.
Requires SymPy. These are independent finite checks, not a formal proof of
Euclidean Ramsey classification or the general results in paper.tex.
"""
from fractions import Fraction as F
from itertools import product, combinations
import json
import random
import sympy as S

D4 = tuple((p, signs) for p in [(0, 1), (1, 0)]
           for signs in product([1, -1], repeat=2))
IDENT = D4[0]
assert IDENT == ((0, 1), (1, 1))


def action(g, v):
    p, signs = g
    return tuple(signs[i] * v[p[i]] for i in range(2))


def seed(bits, t):
    v = (F(3, 5), F(4, 5))
    c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    z = (c*v[0]-s*v[1], s*v[0]+c*v[1])
    return [z if bit else v for bit in bits]


def point(seed_, gs):
    return (F(1),) + tuple(x for g, v in zip(gs, seed_) for x in action(g, v))


def outer(v, w):
    return tuple(a*b for a in v for b in w)


def row(s, t, g):
    return outer(point(s, g), point(t, g))


def anchor(g, indices):
    return tuple(x if i in indices else IDENT for i, x in enumerate(g))


def anchors(b):
    yield (IDENT,) * b
    for j in range(b):
        for g in D4[1:]:
            yield tuple(g if i == j else IDENT for i in range(b))
    for j, k in combinations(range(b), 2):
        for g, h in product(D4[1:], repeat=2):
            yield tuple(g if i == j else h if i == k else IDENT for i in range(b))


def sparse_average(b):
    h = b.bit_length()  # ceil(log2(b+1))
    for a in range(1 << h):
        for g in D4:
            p, signs = g
            yield tuple((p, tuple(s*(-1)**((a & (j+1)).bit_count()%2)
                                  for s in signs)) for j in range(b))


def sum_rows(rows):
    acc = None
    for r in rows:
        if acc is None:
            acc = [F(0)] * len(r)
        for i, x in enumerate(r):
            acc[i] += x
    return tuple(acc)


def average_rows(rows):
    rows = list(rows)
    return tuple(x/len(rows) for x in sum_rows(rows))


def expected_row(s, t):
    b = len(s)
    d = 2*b+1
    m = [[F(0)]*d for _ in range(d)]
    m[0][0] = F(1)
    for j in range(b):
        c = sum(a*z for a, z in zip(s[j], t[j]))/2
        m[2*j+1][2*j+1] = m[2*j+2][2*j+2] = c
    return tuple(x for r in m for x in r)


def check_rotation():
    t, u = S.symbols('t u')
    v = S.Matrix([S.Rational(3,5), S.Rational(4,5)])
    def R(x):
        return S.Matrix([[1-x*x,-2*x],[2*x,1-x*x]])/(1+x*x)
    assert S.simplify((v.T*R(t).T*R(u)*v)[0]-1+2*(t-u)**2/((1+t*t)*(1+u*u))) == 0
    assert S.simplify(R(t).T*R(t)) == S.eye(2)
    return 'symbolic rational identities verified'


def check_sparse():
    rng = random.Random(172)
    tested = 0
    for b in range(1,5):
        for _ in range(3):
            bits = [rng.randrange(2) for _ in range(b)]
            s,t = seed(bits,F(2,7)), seed(bits,F(3,11))
            avg = average_rows(row(s,t,g) for g in sparse_average(b))
            assert avg == expected_row(s,t)
            if b <= 3:
                full = average_rows(row(s,t,g) for g in product(D4, repeat=b))
                assert full == avg
            for g in [tuple(rng.choice(D4) for _ in range(b)) for _ in range(12)]:
                base = row(s,t,(IDENT,)*b)
                ones = [row(s,t,anchor(g,{j})) for j in range(b)]
                rhs = list(base)
                for v in ones:
                    rhs = [a+c-d for a,c,d in zip(rhs,v,base)]
                for j,k in combinations(range(b),2):
                    v = row(s,t,anchor(g,{j,k}))
                    rhs = [a+c-d-e+f for a,c,d,e,f in zip(rhs,v,ones[j],ones[k],base)]
                assert tuple(rhs)==row(s,t,g)
                tested += 1
            assert len(list(anchors(b)))==1+7*b+49*b*(b-1)//2
    return {'sparse_average_cases':12,'full_orbit_average_cases':9,'anchored_row_checks':tested}


def compile_system(A):
    """A is a SymPy integer matrix (possibly with no rows).
    Return (binary rows, J), where J maps original variables to plane weights.
    The full difference-row kernel equals J(ker A).
    """
    m,k=A.shape
    assert k>=1
    bounds=[max([1]+[abs(int(A[i,j])) for i in range(m)]).bit_length()-1 for j in range(k)]
    idx={(j,h):n for n,(j,h) in enumerate((j,h) for j in range(k) for h in range(bounds[j]+1))}
    K=len(idx); b=4*K
    U=S.zeros(K,k)
    for (j,h),i in idx.items(): U[i,j]=2**h
    expanded=[]
    for i in range(m):
        r=[0]*K
        for j in range(k):
            a=int(A[i,j]); s=1 if a>=0 else -1
            for h in range(bounds[j]+1):
                if (abs(a)>>h)&1: r[idx[j,h]]=s
        expanded.append(r)
    for j in range(k):
        for h in range(1,bounds[j]+1):
            r=[0]*K; r[idx[j,h]]=1; r[idx[j,h-1]]=-2; expanded.append(r)
    base=[0,0,1,1]*K
    rows=[base]
    def toggle(indices):
        r=base.copy()
        for i in indices: r[i]=1-r[i]
        rows.append(r)
    for j in range(K):
        q=4*j
        for p,n in [(0,2),(1,2),(0,3)]: toggle([q+p,q+n])
    for r in expanded:
        ix=[]
        for j,a in enumerate(r):
            assert -2<=a<=2
            ix.extend(range(4*j,4*j+a) if a>0 else range(4*j+2,4*j+2-a))
        toggle(ix)
    J=S.zeros(b,k)
    for j in range(K):
        for h in range(4): J[4*j+h,:]=U[j,:]
    assert len(rows)==1+m+b-k
    return rows,J


def check_compiler(A):
    rows,J=compile_system(A)
    B=S.Matrix(rows[1:])-S.ones(len(rows)-1,1)*S.Matrix([rows[0]])
    ns=A.nullspace()
    Z=S.Matrix.hstack(*ns) if ns else S.zeros(A.cols,0)
    assert B*J*Z==S.zeros(B.rows,Z.cols)
    assert J.rank()==A.cols
    assert B.cols-B.rank()==len(ns)
    assert all(sum(int(x!=0) for x in J.row(i))==1 and sum(J.row(i))>0 for i in range(J.rows))
    return {'A':[[int(x) for x in r] for r in A.tolist()],'planes':B.cols,'rows':B.rows,'dimension':len(ns),
            'point_bound':1+7*B.cols+49*B.cols*(B.cols-1)//2+16*(B.cols+1)*B.rows}


def check_square_and_rigidity():
    w=S.symbols('w1:5')
    J=S.Matrix([[1,0,1],[-1,0,1],[0,1,1],[0,-1,1]])
    assert S.Matrix([[-1,-1,1,1]])*J==S.zeros(1,3)
    assert J.rank()==3
    for b in range(2,16):
        E=S.eye(b); B=E[1:,:]-S.ones(b-1,1)*E[0,:]
        assert B.nullspace()==[S.ones(b,1)]
    return {'square_cone_dimension':3,'rigidity_dimensions_checked':list(range(2,16))}


def main():
    examples=[S.Matrix([[1,1,-1,-1]]),S.Matrix([[3,-5,0],[1,1,-7]]),
              S.Matrix([[31,-17,2],[-4,0,9]]),S.zeros(0,2),S.Matrix([[0,0,0]])]
    report={'rotation':check_rotation(),'sparse':check_sparse(),
            'compiler':[check_compiler(A) for A in examples],
            'examples':check_square_and_rigidity(),
            'status':'all exact finite checks passed; no formal verification claimed'}
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
