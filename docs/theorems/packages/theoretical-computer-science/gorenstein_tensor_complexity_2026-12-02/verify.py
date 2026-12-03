#!/usr/bin/env python3
"""Finite checks for the Gorenstein tensor reduction. Python 3; no dependencies.
These tests do not certify the asymptotic bounds, which are proved in paper.tex.
"""
from collections import defaultdict, Counter
from itertools import product, permutations
from math import comb, log
from random import Random


def complete(T, n):
    B = dict(T)
    for i in range(n):
        B[i,n+i,n+i] = 1
        B[n+i,i,n+i] = 1
        B[n+i,n+i,i] = 1
    return {k:v for k,v in B.items() if v}


def add_to(d, key, val, p):
    d[key] = (d.get(key,0) + val) % p
    if not d[key]:
        del d[key]


def basis(i):
    return {i:1}


class Algebra:
    # Basis: 1, W (groups U,V,Q), W*, s.
    def __init__(self, B, n, p):
        self.p = p
        self.n = n
        self.h = h = 6*n
        self.D = D = 2*h+2
        self.s = s = D-1
        self.table = tab = [[{} for _ in range(D)] for _ in range(D)]
        for i in range(D):
            tab[0][i] = tab[i][0] = basis(i)
        for i in range(1,h+1):
            tab[i][h+i] = tab[h+i][i] = basis(s)
        for (i,j,k), c in B.items():
            group = (1+i,1+2*n+j,1+4*n+k)
            for a,b,d in permutations(group):
                add_to(tab[a][b],h+d,c,p)

    def add(self, *args):
        out = {}
        for x in args:
            for i,v in x.items():
                add_to(out,i,v,self.p)
        return out

    def scale(self, a, x):
        return {i:(a*v)%self.p for i,v in x.items() if (a*v)%self.p}

    def mul(self, x, y):
        out = {}
        for i,a in x.items():
            for j,b in y.items():
                for k,c in self.table[i][j].items():
                    add_to(out,k,a*b*c,self.p)
        return out

    def tau(self, x):
        return x.get(self.s,0)

    def polynomial(self, coeffs, x):
        out = {}
        for c in reversed(coeffs):
            out = self.add(self.mul(out,x),self.scale(c,basis(0)))
        return out

    def unit_inverse(self,x):
        a=x.get(0,0)
        assert a
        ai=pow(a,-1,self.p)
        r={i:v for i,v in x.items() if i}
        u=self.scale(-ai,r)
        u2=self.mul(u,u)
        u3=self.mul(u2,u)
        return self.scale(ai,self.add(basis(0),u,u2,u3))


def rank(rows, D, p):
    pivots={}
    for row in rows:
        v=dict(row)
        while v:
            i=min(v)
            if i not in pivots:
                inv=pow(v[i],-1,p)
                pivots[i]={j:(a*inv)%p for j,a in v.items()}
                break
            c=v[i]
            for j,a in pivots[i].items():
                add_to(v,j,-c*a,p)
    return len(pivots)


def flatten_rank(B, size, axis, p):
    rows=[{} for _ in range(size)]
    other=[a for a in range(3) if a!=axis]
    for ijk,v in B.items():
        add_to(rows[ijk[axis]],ijk[other[0]]*size+ijk[other[1]],v,p)
    return rank(rows,size*size,p)


def check(T,n,p,seed):
    B=complete(T,n)
    assert all(flatten_rank(B,2*n,i,p)==2*n for i in range(3))
    A=Algebra(B,n,p)
    E=Algebra({(i,i,i):1 for i in range(2*n)},n,p)
    D,h,s=A.D,A.h,A.s
    for i in range(D):
        assert A.table[0][i]==basis(i)
    degree=lambda i: 0 if i==0 else 1 if i<=h else 2 if i<s else 3
    for i,j in product(range(D),repeat=2):
        assert A.table[i][j]==A.table[j][i]
        for k in A.table[i][j]:
            assert degree(k)==degree(i)+degree(j)
        expected=int((i==0 and j==s) or (i==s and j==0) or
                     (1<=i<=h and j==h+i) or (1<=j<=h and i==h+j))
        assert A.tau(A.table[i][j])==E.tau(E.table[i][j])==expected
    # The pairing is a permutation matrix, hence invertible.
    pairing=[{j:A.tau(A.table[i][j]) for j in range(D) if A.tau(A.table[i][j])} for i in range(D)]
    assert rank(pairing,D,p)==D
    for i,j,k in product(range(D),repeat=3):
        assert A.mul(A.table[i][j],basis(k))==A.mul(basis(i),A.table[j][k]),(i,j,k)
    radical=range(1,D)
    m2=[A.table[i][j] for i,j in product(radical,repeat=2)]
    assert rank(m2,D,p)==h+1
    assert all(all(k>h for k in x) for x in m2)
    m3=[A.table[i][j] for i in range(h+1,D) for j in radical]
    assert rank(m3,D,p)==1 and all(set(x)<= {s} for x in m3)
    assert all(not A.table[s][j] for j in radical)
    # Socle: kernel of the map x -> (x e_j)_{j>0}.
    soc_rows=[]
    for i in range(D):
        soc_rows.append({j*D+k:v for j in radical for k,v in A.table[i][j].items()})
    assert rank(soc_rows,D*D,p)==D-1
    for i,j,k in product(range(n),repeat=3):
        assert A.table[1+i][1+2*n+j].get(h+1+4*n+k,0)==T.get((i,j,k),0)%p
    if all(v in (0,1) for v in T.values()):
        assert all(v==1 for row in A.table for cell in row for v in cell.values())
    rng=Random(seed)
    for _ in range(25):
        x={i:v for i in range(D) if (v:=rng.randrange(p))}
        r={i:v for i,v in x.items() if i}
        a=x.get(0,0)
        coeffs=[rng.randrange(p) for _ in range(6)]
        if p==2:
            assert not A.mul(r,r)
            fa=sum(c*pow(a,j,p) for j,c in enumerate(coeffs))%p
            fp=sum(j*c*pow(a,j-1,p) for j,c in enumerate(coeffs) if j)%p
            ans=A.add(A.scale(fa,basis(0)),A.scale(fp,r))
            assert A.polynomial(coeffs,x)==E.polynomial(coeffs,x)==ans
            # Rational evaluation by a denominator with nonzero constant at x.
            denom=[(1-a)%p,1]
            aa=A.mul(A.polynomial(coeffs,x),A.unit_inverse(A.polynomial(denom,x)))
            ee=E.mul(E.polynomial(coeffs,x),E.unit_inverse(E.polynomial(denom,x)))
            assert aa==ee
        if a:
            inv=A.unit_inverse(x)
            assert A.mul(x,inv)==basis(0)
            if p==2:
                assert inv==E.unit_inverse(x)
        if p!=2:
            u={i:v for i,v in r.items() if 1<=i<=2*n}
            v={i:z for i,z in r.items() if 1+2*n<=i<=4*n}
            inv=A.unit_inverse(A.add(basis(0),u,v))
            qdual=set(range(h+1+4*n,h+1+6*n))
            target=A.scale(2,{i:z for i,z in A.mul(u,v).items() if i in qdual})
            assert {i:z for i,z in inv.items() if i in qdual}==target
    return D**3


def check_orbits():
    rng=Random(975)
    for d,k in [(2,2),(2,3),(3,2)]:
        indices=list(product(range(d),repeat=3))
        words=list(product(range(d),repeat=k))
        seen=set()
        for I,J,K in product(words,repeat=3):
            hist=Counter(zip(I,J,K))
            g=tuple(hist[a] for a in indices)
            seen.add(g)
            for p in (2,3,5):
                coeff={a:rng.randrange(p) for a in indices}
                lhs=1
                for a in zip(I,J,K):
                    lhs=lhs*coeff[a]%p
                rhs=1
                for a,m in zip(indices,g):
                    rhs=rhs*pow(coeff[a],m,p)%p
                assert lhs==rhs
        H=comb(k+d**3-1,d**3-1)
        assert len(seen)==H<= (k+1)**(d**3)
        print(f'orbit partition d={d}, k={k}: {H} blocks, local dimension {H*d**k}; identity OK')


def main():
    rng=Random(20261202)
    count=0
    for p in (2,3,5,7):
        for n in (1,2,3):
            for binary in (True,False):
                T={a:rng.randrange(2 if binary else p) for a in product(range(n),repeat=3)}
                count+=check(T,n,p,rng.randrange(10**9))
                print(f'F_{p}, tensor {n}x{n}x{n}, {"binary" if binary else "general"}: D={12*n+2}; all structural and formula checks OK')
    for p in (2,3):
        count+=check({},2,p,19)
        print(f'F_{p}, zero original tensor: completion and all checks OK')
    print(f'Checked associativity on {count:,} basis triples in total.')
    check_orbits()
    low=2/(3**0.5); high=10161/8503
    assert 9/8<low<high<1.195
    print(f'Numerical comparisons: 9/8={9/8:.12f}, lower={low:.12f}, upper={high:.12f}')
    print('PASS: all finite checks. These are not checks of upstream or asymptotic proofs.')

if __name__=='__main__':
    main()
