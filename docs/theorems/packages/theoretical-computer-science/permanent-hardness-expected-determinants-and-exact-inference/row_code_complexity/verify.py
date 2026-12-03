#!/usr/bin/env python3
"""Exact finite tests for the row-code decoder. No external dependencies.

Words are tuples. A polynomial is a dict word -> coefficient, reduced modulo
p (p=0 means integers). Matrices are sparse dict (row,col) -> polynomial.
This is a check of identities, not a proof of asymptotic circuit lower bounds.
"""
from itertools import product, permutations
from collections import defaultdict
from math import comb, factorial
from random import Random

ONE = {(): 1}


def norm(x, p):
    return x % p if p else x


def add(a, b, p, scale=1):
    c = dict(a)
    for w, v in b.items():
        v = norm(c.get(w, 0) + scale*v, p)
        if v:
            c[w] = v
        else:
            c.pop(w, None)
    return c


def mul(a, b, p):
    c = {}
    for u, x in a.items():
        for v, y in b.items():
            w = u+v
            z = norm(c.get(w, 0)+x*y, p)
            if z:
                c[w] = z
            else:
                c.pop(w, None)
    return c


def ma(a, b, p, scale=1):
    c = dict(a)
    for ij, v in b.items():
        z = add(c.get(ij, {}), v, p, scale)
        if z:
            c[ij] = z
        else:
            c.pop(ij, None)
    return c


def mm(a, b, p):
    rows = defaultdict(list)
    for (k, j), v in b.items():
        rows[k].append((j, v))
    c = {}
    for (i, k), u in a.items():
        for j, v in rows[k]:
            ij = i,j
            z = add(c.get(ij, {}), mul(u,v,p), p)
            if z:
                c[ij] = z
            else:
                c.pop(ij, None)
    return c


def identity(m):
    return {(i,i): ONE for i in range(m)}


def sign(perm):
    return (-1)**sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])


def row_dp(e, one, plus, times, signed):
    n = len(e)
    dp = {0: one}
    for mask in range(1, 1<<n):
        k = mask.bit_count()-1
        f = {}
        for j in range(n):
            if mask>>j & 1:
                s = (-1)**((mask>>(j+1)).bit_count()) if signed else 1
                f = plus(f,times(dp[mask ^ (1<<j)], e[k][j]),s)
        dp[mask] = f
    return dp[(1<<n)-1]


def expand(e,p,signed):
    n=len(e)
    f={}
    for perm in permutations(range(n)):
        term=ONE
        for i,j in enumerate(perm):
            term=mul(term,e[i][j],p)
        f=add(f,term,p,sign(perm) if signed else 1)
    return f


def generic(n):
    return [[{((i,j),):1} for j in range(n)] for i in range(n)]


def balanced(n):
    ell=2
    while comb(ell,ell//2)<n:
        ell+=2
    codes=[w for w in product(range(2),repeat=ell) if sum(w)==ell//2][:n]
    return ell,codes


def code_word_rows(n, words, shifts):
    e=[]; dual=[]
    for i in range(n):
        row=[words[(j-i)%n] if shifts else words[j] for j in range(n)]
        e.append([{w:1} for w in row])
        dual.append({w:{((i,j),):1} for j,w in enumerate(row)})
    return e,dual


def inverse(A,p):
    n=len(A)
    M=[list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        i=next(i for i in range(j,n) if M[i][j]%p)
        M[j],M[i]=M[i],M[j]
        c=pow(M[j][j]%p,-1,p)
        M[j]=[(c*x)%p for x in M[j]]
        for i in range(n):
            if i!=j:
                c=M[i][j]
                M[i]=[(x-c*y)%p for x,y in zip(M[i],M[j])]
    return [row[n:] for row in M]


def mixed_rows(n,q,ell,p,rng):
    words=list(product(range(q),repeat=ell))
    e=[]; dual=[]
    for i in range(n):
        B=[[int(j==k) for k in range(n)] for j in range(n)]
        for _ in range(5*n):
            a,b=rng.sample(range(n),2)
            c=rng.randrange(p)
            B[a]=[(x+c*y)%p for x,y in zip(B[a],B[b])]
        R=inverse(B,p)
        coeff=[row+[rng.randrange(p) for _ in words[n:]] for row in B]
        e.append([{w:c for w,c in zip(words,row) if c} for row in coeff])
        dual.append({w:{((i,j),):c for j,c in enumerate(row) if c}
                     for w,row in zip(words,R)})
    return e,dual


def decoder(q,ell,dual):
    n=len(dual)
    states=[(i,u) for i in range(n) for h in range(ell)
            for u in product(range(q),repeat=h)] + [(n,())]
    idx={u:i for i,u in enumerate(states)}
    As=[{} for _ in range(q)]
    for i,u in states[:-1]:
        for a in range(q):
            v=u+(a,)
            if len(v)<ell:
                t=(i,v); weight=ONE
            else:
                t=(i+1,()); weight=dual[i].get(v,{})
            if weight:
                As[a][idx[i,u],idx[t]]=weight
    return As,len(states)


def eval_matrix(g,As,m,p):
    acc={}
    for w,c in g.items():
        t=identity(m)
        for a in w:
            t=mm(t,As[a],p)
        acc=ma(acc,t,p,c)
    return acc


def check(q,ell,e,dual,p,signed):
    n=len(e)
    expected=expand(generic(n),p,signed)
    encoded=row_dp(e,ONE,lambda a,b,c:add(a,b,p,c),lambda a,b:mul(a,b,p),signed)
    assert encoded==expand(e,p,signed)
    As,m=decoder(q,ell,dual)
    E=[[eval_matrix(eij,As,m,p) for eij in row] for row in e]
    # Evaluate the actual shared subset DAG with matrix substitutions at input.
    out=row_dp(E,identity(m),lambda a,b,c:ma(a,b,p,c),lambda a,b:mm(a,b,p),signed)
    assert out.get((0,m-1),{})==expected
    # Independently decode every monomial of the expanded output.
    decoded={}
    for w,c in encoded.items():
        t=ONE
        for i in range(n):
            t=mul(t,dual[i].get(w[i*ell:(i+1)*ell],{}),p)
        decoded=add(decoded,t,p,c)
    assert decoded==expected
    # Add terms of wrong degree: the decoder must suppress them.
    for w in [(),(0,)*(n*ell-1),(0,)*(n*ell+1)]:
        assert not eval_matrix({w:1},As,m,p).get((0,m-1),{})
    return len(encoded),m


def test_path(n,p,signed,rng):
    ell,words=balanced(n); d=n*ell
    e,_=code_word_rows(n,words,False)
    f=expand(e,p,signed)
    assert len(f)==factorial(n)
    assert all(len(w)==d and sum(w)==d//2 for w in f)
    assert norm(sum(f.values()),p)==(0 if signed else norm(factorial(n),p))
    tests=list(product(range(2),repeat=d)) if n==2 else list(f)+[tuple(rng.randrange(2) for _ in range(d)) for _ in range(24)]
    for w in tests:
        A=[{},{}]
        for i,a in enumerate(w):
            A[a][i,i+1]=ONE
        # A shared-circuit evaluation, with extra terms of the wrong degree.
        E=[[eval_matrix(eij,A,d+1,p) for eij in row] for row in e]
        out=row_dp(E,identity(d+1),lambda a,b,c:ma(a,b,p,c),lambda a,b:mm(a,b,p),signed)
        c=f.get(w,0)
        assert out==({(0,d):{():c}} if c else {})
        g=add(f,{():1,(0,)*(d-1):1,(1,)*(d+1):1},p)
        assert eval_matrix(g,A,d+1,p).get((0,d),{})==({():c} if c else {})
    return len(tests)


def main():
    rng=Random(20261202)
    checks=0; paths=0
    for p in (0,2,3,5,101):
        for n in (2,3,4,5):
            for signed in (False,True):
                e,dual=code_word_rows(n,[(j,) for j in range(n)],True)
                count,m=check(n,1,e,dual,p,signed)
                assert count==factorial(n) and m==n+1
                checks+=1
                ell,words=balanced(n)
                e,dual=code_word_rows(n,words,False)
                count,m=check(2,ell,e,dual,p,signed)
                assert count==factorial(n) and m==1+n*(2**ell-1)
                checks+=1
        for n in (2,3):
            for signed in (False,True):
                paths+=test_path(n,p,signed,rng)
    print(f"PASS: {checks} circulant and balanced binary cases over Z and F_2,F_3,F_5,F_101.")
    mixed=0
    for p in (2,3,5,101):
        for n,q,ell in [(2,2,1),(3,3,1),(3,2,2),(4,2,2),(4,2,3)]:
            for signed in (False,True):
                e,dual=mixed_rows(n,q,ell,p,rng)
                check(q,ell,e,dual,p,signed)
                mixed+=1
    print(f"PASS: {mixed} independently generated full-rank linear row-code cases over prime fields.")
    print(f"PASS: {paths} colored nilpotent matrix tests, including wrong-degree terms and characteristic two.")
    print("PASS: explicit expansion, shared subset DAG, matrix decoder, and direct word decoder agree.")
    print("These are exact finite identity checks; the imported asymptotic lower bound is assumed.")

if __name__=='__main__':
    main()
