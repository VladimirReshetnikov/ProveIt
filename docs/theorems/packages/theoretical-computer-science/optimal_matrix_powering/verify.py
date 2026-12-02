#!/usr/bin/env python3
"""Exact reference checks over prime fields, not an asymptotically fast implementation.
Run: python3 verify.py.  Only the Python standard library is required.
"""
from itertools import product
from random import Random


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mm(a, b, p):
    return [[sum(x*y for x, y in zip(row, col)) % p for col in zip(*b)] for row in a]


def mpow(a, k, p):
    r = eye(len(a))
    while k:
        if k & 1:
            r = mm(r, a, p)
        k >>= 1
        if k:
            a = mm(a, a, p)
    return r


def inv(a, p):
    n = len(a)
    w = [r[:] + s[:] for r, s in zip(a, eye(n))]
    for i in range(n):
        j = next((j for j in range(i,n) if w[j][i] % p), None)
        if j is None:
            return None
        w[i], w[j] = w[j], w[i]
        u = pow(w[i][i], -1, p)
        w[i] = [x*u % p for x in w[i]]
        for j in range(n):
            if j != i:
                u = w[j][i]
                w[j] = [(x-u*y) % p for x,y in zip(w[j],w[i])]
    return [r[n:] for r in w]


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def sub(a,b,p):
    return trim([((a[i] if i < len(a) else 0)-(b[i] if i < len(b) else 0)) % p
                 for i in range(max(len(a),len(b)))])


def mul(a,b,p):
    if not a or not b:
        return []
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % p
    return trim(c)


def divrem(a,b,p):
    a,b = trim(a),trim(b)
    if not b:
        raise ZeroDivisionError
    q = [0]*max(0,len(a)-len(b)+1)
    z = pow(b[-1],-1,p)
    while len(a) >= len(b):
        j = len(a)-len(b)
        u = a[-1]*z % p
        q[j] = u
        for i,x in enumerate(b):
            a[i+j] = (a[i+j]-u*x) % p
        a = trim(a)
    return trim(q),a


def rem(a,b,p):
    return divrem(a,b,p)[1]


def gcd(a,b,p):
    while b:
        a,b = b,rem(a,b,p)
    return [(x*pow(a[-1],-1,p)) % p for x in a] if a else []


def ppower(a,k,f,p):
    r = rem([1],f,p)
    a = rem(a,f,p)
    while k:
        if k & 1:
            r = rem(mul(r,a,p),f,p)
        k >>= 1
        if k:
            a = rem(mul(a,a,p),f,p)
    return r


def reciprocal(a, length, p):
    """Newton doubling, also in characteristic 2."""
    assert a and a[0] == 1
    if length == 0:
        return []
    g, t = [1], 1
    while t < length:
        t = min(2*t, length)
        g = mul(g,sub([2 % p],mul(a[:t],g,p)[:t],p),p)[:t]
    return trim(g[:length])


def fixed_remainder(h,f,p):
    """Reversed-quotient remainder for degree(h) <= 2d-2, monic f."""
    d = len(f)-1
    assert f[-1] == 1 and len(h) <= 2*d-1
    if len(h) <= d:
        return trim(h)
    hpad = list(h)+[0]*(2*d-1-len(h))
    qr = mul(hpad[::-1][:d-1],reciprocal(f[::-1],d-1,p),p)[:d-1]
    q = (qr+[0]*(d-1-len(qr)))[::-1]
    r = sub(h,mul(q,f,p),p)
    assert len(r) <= d
    return r


def companion(f,p):
    d = len(f)-1
    c = [[0]*d for _ in range(d)]
    for j in range(d-1):
        c[j+1][j] = 1
    for i in range(d):
        c[i][-1] = -f[i] % p
    return c


def comp_power(f,k,p):
    d = len(f)-1
    r = ppower([0,1],k,f,p)
    cols = []
    for _ in range(d):
        cols.append(r+[0]*(d-len(r)))
        r = rem([0]+r,f,p)
    return [list(row) for row in zip(*cols)]


def cyclic_power(a,k,p):
    """Reference fixed-e1 Krylov algorithm, returns None for a noncyclic input.
    Uses sequential Krylov and schoolbook arithmetic rather than fast doubling.
    For noncyclic inputs the report uses deterministic Frobenius decomposition.
    """
    n = len(a)
    v = [[int(i==0)] for i in range(n)]
    cols = []
    for _ in range(n):
        cols.append([r[0] for r in v])
        v = mm(a,v,p)
    s = [list(row) for row in zip(*cols)]
    si = inv(s,p)
    if si is None:
        return None
    c = [r[0] for r in mm(si,v,p)]
    f = [-x % p for x in c]+[1]
    return mm(mm(s,comp_power(f,k,p),p),si,p)


def degree_period(f,p):
    """Prime-field version of the degree-sensitive period, with no factoring."""
    n = len(f)-1
    h = rem([0,1],f,p)
    G = [1]
    pp = 1
    while pp < n:
        pp *= p
    D, degrees = pp, []
    for i in range(1,n+1):
        h = ppower(h,p,f,p)
        g = gcd(f,sub(h,[0,1],p),p)
        e,r = divrem(g,gcd(g,G,p),p)
        assert not r
        if len(e)>1:
            degrees.append(i)
            D *= p**i-1
            G = mul(G,e,p)
    assert sum(degrees)<=n
    return D,degrees


def reduce_exp(k,n,D):
    return k if k<n else n+(k-n)%D


def matrix_period_universal(n,p):
    # Valid for every n-by-n matrix, no input characteristic polynomial needed.
    D=1
    while D<n:
        D*=p
    for i in range(1,n+1):
        D*=p**i-1
    return D


def charpoly_bruteforce(a,p):
    """Tiny-input reference: determinant by Leibniz rule, no divisions."""
    from itertools import permutations
    n=len(a)
    f=[]
    for perm in permutations(range(n)):
        sign=(-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        term=[sign%p]
        for i,j in enumerate(perm):
            term=mul(term,[-a[i][j]%p]+([1] if i==j else []),p)
        f=sub(f,[-x%p for x in term],p)
    assert len(f)==n+1 and f[-1]==1
    return f


def test():
    rng=Random(20261202)
    counts={"block product gadget":0,"companion powers":0,"reciprocal remainders":0,
            "cyclic matrix powers":0,"noncyclic inputs recognized":0,"degree-sensitive periods":0,
            "exhaustive binary matrix periods":0}
    for p in [2,3,5,101]:
        for m in [1,2,3]:
            for k in [2,3,4,5,8,17,64,257,2**80+11]:
                x=[[rng.randrange(p) for _ in range(m)] for _ in range(m)]
                y=[[rng.randrange(p) for _ in range(m)] for _ in range(m)]
                a=[[0]*(3*m) for _ in range(3*m)]
                for i in range(m):
                    a[2*m+i][2*m+i]=1
                    for j in range(m):
                        a[i][m+j]=x[i][j]
                        a[m+i][2*m+j]=y[i][j]
                got=mpow(a,k,p)
                assert [r[2*m:] for r in got[:m]]==mm(x,y,p)
                counts["block product gadget"]+=1
        for n in range(1,8):
            for _ in range(12):
                f=[rng.randrange(p) for _ in range(n)]+[1]
                a=companion(f,p)
                k=(1<<rng.randrange(1,90))+rng.randrange(20)
                assert comp_power(f,k,p)==mpow(a,k,p)
                counts["companion powers"]+=1
                h=[rng.randrange(p) for _ in range(2*n-1)]
                assert fixed_remainder(h,f,p)==rem(h,f,p)
                counts["reciprocal remainders"]+=1
                D,_=degree_period(f,p)
                assert mpow(a,k,p)==mpow(a,reduce_exp(k,n,D),p)
                counts["degree-sensitive periods"]+=1
                b=[[rng.randrange(p) for _ in range(n)] for _ in range(n)]
                got=cyclic_power(b,k,p)
                if got is None:
                    counts["noncyclic inputs recognized"]+=1
                else:
                    assert got==mpow(b,k,p)
                    counts["cyclic matrix powers"]+=1
    # All 2x2 and 3x3 binary matrices, including noncyclic and singular cases.
    for n in [1,2,3]:
        p=2
        for flat in product(range(p),repeat=n*n):
            a=[list(flat[i*n:(i+1)*n]) for i in range(n)]
            f=charpoly_bruteforce(a,p)
            D,degs=degree_period(f,p)
            universal=matrix_period_universal(n,p)
            assert universal % D == 0
            for k in [1,n,n+1,2**40+123]:
                assert mpow(a,k,p)==mpow(a,reduce_exp(k,n,D),p)
            counts["exhaustive binary matrix periods"]+=1
    print("All exact verification checks passed.")
    for k,v in counts.items(): print(f"{k}: {v}")
    print("No floating-point arithmetic; seed 20261202.")
    print("The tests check identities, not asymptotic bounds or formal proofs.")

if __name__=='__main__':
    test()
