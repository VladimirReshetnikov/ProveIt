#!/usr/bin/env python3
"""Exact finite checks for the research note; no external dependencies.

These tests verify finite algebra and probability identities, not the imported
column estimate or asymptotic probability theorems. Run: python3 verify.py
"""
from itertools import combinations, product
from fractions import Fraction
from math import gcd, factorial


def rank(a):
    """Exact integer elimination, with row content removal to limit growth."""
    a = [list(row) for row in a]
    if not a:
        return 0
    n = len(a[0])
    r = 0
    for j in range(n):
        q = next((i for i in range(r, len(a)) if a[i][j]), None)
        if q is None:
            continue
        a[r], a[q] = a[q], a[r]
        for i in range(r + 1, len(a)):
            if a[i][j]:
                pivot, entry = a[r][j], a[i][j]
                a[i] = [pivot * x - entry * y for x, y in zip(a[i], a[r])]
                g = 0
                for x in a[i]:
                    g = gcd(g, x)
                if g > 1:
                    a[i] = [x // g for x in a[i]]
        r += 1
        if r == len(a):
            break
    return r


def det(a):
    """Exact determinant by cofactor expansion, small sizes only."""
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * x * det([row[:j] + row[j+1:] for row in a[1:]])
               for j, x in enumerate(a[0]) if x)


def symmetric(n, alphabet):
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    for vals in product(alphabet, repeat=len(idx)):
        a = [[0]*n for _ in range(n)]
        for (i,j), v in zip(idx, vals):
            a[i][j] = a[j][i] = v
        yield a, vals.count(1)


def submat(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def max_volume_checks():
    count = replacements = cross_identities = 0
    for alphabet in ((0,1),(-1,1)):
        for n in range(1,5):
            for a,_ in symmetric(n,alphabet):
                count += 1
                r = rank(a)
                if r == 0:
                    assert not any(map(any,a))
                    continue
                principal = [(abs(det(submat(a,I,I))),I) for I in combinations(range(n),r)]
                vol,I = max(principal)
                B = submat(a,I,I)
                delta = det(B)
                assert vol > 0 and abs(delta) == vol
                J = [j for j in range(n) if j not in I]
                vs = []
                for j in J:
                    z = [a[i][j] for i in I]
                    v = []
                    for l in range(r):
                        repl = [row[:l]+[z[i]]+row[l+1:] for i,row in enumerate(B)]
                        v.append(Fraction(det(repl),delta))
                        Inew = list(I)
                        Inew[l] = j
                        assert det(submat(a,Inew,Inew)) == delta*v[-1]**2
                        assert abs(v[-1]) <= 1
                        replacements += 1
                    assert all(sum(B[i][l]*v[l] for l in range(r))==z[i] for i in range(r))
                    vs.append(v)
                for j,v in zip(J,vs):
                    for l in J:
                        assert sum(a[l][I[i]]*v[i] for i in range(r))==a[l][j]
                        cross_identities += 1
    print(f"Maximum-volume certificates: {count} matrices; {replacements} replacements; {cross_identities} Schur entries: PASS")


def regularization_checks():
    count = 0
    # D*T is integer, and scalar multiplication preserves rank.
    for n in range(1,4):
        for core_alphabet in ((-1,1),(0,1)):
            for a,_ in symmetric(n,core_alphabet):
                for k in range(3):
                    D = factorial(n)*(1+k)**n+1
                    for flat in product(core_alphabet,repeat=k*n):
                        X = [list(flat[i*n:(i+1)*n]) for i in range(k)]
                        T = [[D*a[i][j]+sum(row[i]*row[j] for row in X)
                              for j in range(n)] for i in range(n)]
                        assert rank(T) == rank(a+X)
                        count += 1
    # A fixed positive scale can fail for indefinite matrices.
    assert rank([[-1+1]]) == 0 and rank([[-1],[1]]) == 1
    print(f"Exact rational regularization: {count} stacked systems: PASS")


def atom_checks():
    n = 4
    rows = list(product((-1,0,1),repeat=n))
    signs = list(product((-1,1),repeat=n))
    biases = [(1,10),(1,4),(1,2),(3,4),(9,10)]
    count = 0
    for a,b in combinations(rows,2):
        L=[a,b]
        if rank(L)!=2:
            continue
        if any(rank([list(row[:i]+row[i+1:]) for row in L])<2 for i in range(n)):
            continue
        solutions=[s for s in signs if all(sum(x*y for x,y in zip(row,s))==0 for row in L)]
        for u,v in biases:
            numerator=sum(u**s.count(1)*(v-u)**s.count(-1) for s in solutions)
            assert numerator <= (u**3+(v-u)**3)*v**(n-3)
            count += 1
    print(f"Two-dimensional sign atom inequality: {count} exact weighted tests: PASS")


def sequential_checks():
    """Compare exact survival probabilities with Poisson-binomial domination.

    Kernels here are fixed integer column spaces with no coordinate vector;
    the rows are independent heterogeneous random signs.
    """
    bases = [
        [[1, -1, 0]],
        [[1, -1, 0], [0, 1, -1]],
        [[1, -1, 0, 0], [0, 0, 1, -1]],
        [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]],
    ]
    biases = [(0,1),(1,4),(1,2),(3,4),(1,1)]
    count = 0
    for L in bases:
        r, n = len(L),len(L[0])
        assert rank(L)==r
        assert all(rank([row[:i]+row[i+1:] for row in L])==r for i in range(n))
        signs=list(product((-1,1),repeat=n))
        # Group identical restrictions of each new row on the given basis.
        for ds in product(biases,repeat=3):
            row_laws=[]
            for u,v in ds:
                weights={}
                for x in signs:
                    y=tuple(sum(a*b for a,b in zip(x,z)) for z in L)
                    w=Fraction(u**x.count(1)*(v-u)**x.count(-1),v**n)
                    if w: weights[y]=weights.get(y,Fraction(0))+w
                row_laws.append(list(weights.items()))
            surv=[Fraction(0)]*(r+1)
            for rows in product(*row_laws):
                rr=rank([x for x,w in rows])
                w=rows[0][1]*rows[1][1]*rows[2][1]
                surv[r-rr]+=w
            for d in range(1,min(2,r)+1):
                a=[Fraction(u*u+(v-u)**2,v*v) if d==1 else
                   Fraction(u**3+(v-u)**3,v**3) for u,v in ds]
                pb=[Fraction(1)]
                for aa in a:
                    nxt=[Fraction(0)]*(len(pb)+1)
                    for j,x in enumerate(pb):
                        nxt[j]+=x*aa
                        nxt[j+1]+=x*(1-aa)
                    pb=nxt
                assert sum(surv[d:])<=sum(pb[:r-d+1])
                count+=1
    print(f"Sequential span/Poisson-binomial domination: {count} exact heterogeneous cases: PASS")


def exact_small_probabilities():
    p=Fraction(1,4)
    b=1-p
    print("\nExact core-only probabilities at p=1/4 (finite size, not asymptotic proof)")
    print("n  ensemble  P(null>=1)   P(null>=2)   nth-root P(null>=2)")
    for n in range(2,6):
        N=n*(n+1)//2
        for alphabet,name in (((0,1),'bits'),((-1,1),'signs')):
            w=[0]*(n+1)
            pair=triple=zeros1=zeros2=0
            for a,c in symmetric(n,alphabet):
                weight=3**(N-c)  # probabilities have common denominator 4**N
                w[n-rank(a)]+=weight
                if a[0]==a[1]:
                    pair+=weight
                if n>=3 and a[0]==a[1]==a[2]:
                    triple+=weight
                if not any(a[0]):
                    zeros1+=weight
                    if not any(a[1]):
                        zeros2+=weight
            D=4**N
            assert sum(w)==D
            if name=='signs':
                assert Fraction(pair,D)==(p**3+b**3)*(p**2+b**2)**(n-2)
                if n>=3:
                    assert Fraction(triple,D)==(p**6+b**6)*(p**3+b**3)**(n-3)
            else:
                assert Fraction(zeros1,D)==b**n
                assert Fraction(zeros2,D)==b**(2*n-1)
            P1=Fraction(sum(w[1:]),D)
            P2=Fraction(sum(w[2:]),D)
            print(f"{n}  {name:8s}  {float(P1):.8f}   {float(P2):.8f}   {float(P2)**(1/n):.8f}")
    print("Exact duplicate-row and zero-row lower-bound identities: PASS")


if __name__ == '__main__':
    max_volume_checks()
    regularization_checks()
    atom_checks()
    sequential_checks()
    exact_small_probabilities()
