#!/usr/bin/env python3
"""Small, exact, reproducible checks of the reductions in paper.tex.
No external packages. These do not test the assumed circuit lower bounds or
prove the universal hitting-set guarantee. All arithmetic is exact mod p.
"""
from itertools import combinations, product, permutations
from functools import lru_cache
import random

RNG = random.Random(20261202)


def subm(M, inds):
    return [[M[i][j] for j in inds] for i in inds]


def pf_brute(M, p):
    n = len(M)
    if n % 2:
        return 0
    if not n:
        return 1
    return sum((-1)**(j+1) * M[0][j] * pf_brute(subm(M, [i for i in range(1, n) if i != j]), p)
               for j in range(1, n)) % p


def pf_divfree(M, p):
    """The J+tM truncated Schur-elimination algorithm (Lemma 4.3)."""
    n = len(M)
    if n % 2:
        return 0
    if not n:
        return 1
    r = n // 2
    def c(a): return (a % p,) + (0,) * r
    def add(a,b): return tuple((x+y)%p for x,y in zip(a,b))
    def neg(a): return tuple(-x%p for x in a)
    def sub(a,b): return add(a,neg(b))
    def mul(a,b):
        return tuple(sum(a[i]*b[k-i] for i in range(k+1))%p for k in range(r+1))
    def inv(a):
        assert a[0] == 1
        v=sub(c(1),a)
        z=w=c(1)
        for _ in range(r):
            w=mul(w,v); z=add(z,w)
        assert mul(a,z)==c(1)
        return z
    B = [[((1 if i%2==0 and j==i+1 else -1 if j%2==0 and i==j+1 else 0)%p,
            M[i][j]%p)+(0,)*(r-1) for j in range(n)] for i in range(n)]
    acc=c(1)
    while B:
        a=B[0][1]; ai=inv(a); acc=mul(acc,a)
        k=len(B)
        # A^{-1} = [[0,-a^{-1}],[a^{-1},0]].
        C=[[add(B[i][j],mul(ai,sub(mul(B[1][i],B[0][j]),mul(B[0][i],B[1][j]))))
            for j in range(2,k)] for i in range(2,k)]
        assert all(C[i][i]==c(0) for i in range(len(C)))
        B=C
    return acc[r]


def alternating(n,p):
    M=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        M[i][j]=RNG.randrange(p); M[j][i]=-M[i][j]%p
    return M


def check_pf():
    count=0
    for p in (2,3,5,7):
        for n in (0,2,4,6,8,10):
            for _ in range(25):
                M=alternating(n,p)
                assert pf_divfree(M,p)==pf_brute(M,p),(p,n,M)
                count+=1
    return count


def network_compiler(n, local, p, pins=None):
    """local entries are (mandatory_count, [(bit,sign),...], alternating M).
    Edges stored as (upper-triangular weight, variable mask), including marker
    monomials. Forced pins remove marker edges.
    """
    pins=pins or {}
    edges={}; ports=[[] for _ in range(n)]; total=0; dummy=[]
    def new():
        nonlocal total
        k=total; total+=1; return k
    def edge(u,v,w,mask=0):
        if u>v: u,v,w=v,u,-w
        assert u!=v and (u,v) not in edges
        if w%p: edges[u,v]=(w%p,mask)
    for mandatory, inc, M in local:
        ids=[new() for _ in M]
        for k,(i,s) in enumerate(inc): ports[i].append((ids[mandatory+k],s))
        for u,v in combinations(range(len(M)),2): edge(ids[u],ids[v],M[u][v])
    for i, pair in enumerate(ports):
        assert len(pair)<=2
        while len(pair)<2:
            v=new(); dummy.append(v); pair.append((v,pair[0][1] if pair else 0))
        (u,s),(v,t)=pair
        def mark(u,v,b):
            if i not in pins or pins[i]==b: edge(u,v,1,b<<i)
        a=new()
        if s==t:
            c=new()
            mark(a,c,1^s); mark(u,a,s); edge(c,v,1)
        else:
            # u unavailable -> b XOR s=0 -> b=s.
            mark(u,a,s); mark(a,v,t)
    if total%2: dummy.append(new())
    for u,v in combinations(dummy,2): edge(u,v,1)
    return total, edges


def pf_coeffs(n, edges, p):
    """Sparse exact expansion of the Pfaffian as mask -> coefficient."""
    @lru_cache(None)
    def rec(ids):
        if not ids: return {0:1}
        i=ids[0]; out={}
        for jj,j in enumerate(ids[1:],1):
            if (i,j) not in edges: continue
            w,m=edges[i,j]
            for a,v in rec(ids[1:jj]+ids[jj+1:]).items():
                assert not (a&m), 'marker variable used twice'
                t=a|m
                out[t]=(out.get(t,0)+(-1)**(jj+1)*w*v)%p
        return {k:v for k,v in out.items() if v}
    return rec(tuple(range(n)))


def expected_local(n,local,p,b):
    a=1
    for mandatory,inc,M in local:
        ids=list(range(mandatory))+[mandatory+k for k,(i,s) in enumerate(inc) if ((b>>i)&1)^s]
        a=a*pf_brute(subm(M,ids),p)%p
    return a


def filter_mobius(coeffs, n, truth, p, d):
    """Circuit formula sum_S c_S sum_{U subset S} (-1)^|U| Z_U P,
    evaluated symbolically as a small sparse coefficient dictionary."""
    out={}
    for k in range(d+1):
        for inds in combinations(range(n),k):
            S=sum(1<<i for i in inds)
            U=S; c=0
            while True:
                c+=(-1)**(k-U.bit_count())*truth[U]
                if U==0: break
                U=(U-1)&S
            c%=p
            if not c: continue
            U=S
            while True:
                for b,a in coeffs.items():
                    if not b&U: out[b]=(out.get(b,0)+c*(-1)**U.bit_count()*a)%p
                if U==0: break
                U=(U-1)&S
    return {b:a for b,a in out.items() if a}


def check_network():
    count=0
    for p in (2,3,5):
        for _ in range(50):
            n=RNG.randrange(1,6); k=RNG.randrange(1,4)
            inc=[[] for _ in range(k)]
            for i in range(n):
                for v in RNG.sample(range(k),RNG.randrange(min(2,k)+1)):
                    inc[v].append((i,RNG.randrange(2)))
            local=[]
            for I in inc:
                a=RNG.randrange(3); local.append((a,I,alternating(a+len(I),p)))
            pins={i:RNG.randrange(2) for i in range(n) if RNG.random()<.25}
            n0,edges=network_compiler(n,local,p,pins)
            coeffs=pf_coeffs(n0,edges,p)
            expected={}
            for b in range(1<<n):
                if any(((b>>i)&1)!=x for i,x in pins.items()): continue
                a=expected_local(n,local,p,b)
                if a: expected[b]=a
            assert set(coeffs)==set(expected),(p,local,pins,coeffs,expected)
            assert all(coeffs[b] in (a,-a%p) for b,a in expected.items())
            # Nonlinear quadratic parity-style predicate.
            truth=[(1+(b.bit_count()*(b.bit_count()-1)//2))%p for b in range(1<<n)]
            filtered=filter_mobius(coeffs,n,truth,p,min(2,n))
            assert filtered=={b:a*truth[b]%p for b,a in coeffs.items() if a*truth[b]%p}
            # Evaluate compiled matrix at a random finite-field point and compare.
            x=[RNG.randrange(p) for _ in range(n)]; M=[[0]*n0 for _ in range(n0)]
            for (i,j),(w,mask) in edges.items():
                w=w*(x[mask.bit_length()-1] if mask else 1)%p
                M[i][j]=w; M[j][i]=-w%p
            def mon(b):
                a=1
                for i in range(n):
                    if b>>i&1: a=a*x[i]%p
                return a
            assert pf_divfree(M,p)==sum(a*mon(b) for b,a in coeffs.items())%p
            count+=1
    return count


def ut3mul(a,b,p):
    x,y,z=a; u,v,w=b
    return ((x+u)%p,(y+v)%p,(z+w+x*v)%p)


def mobius(truth,n,p):
    c=list(truth)
    for i in range(n):
        for b in range(1<<n):
            if b>>i&1: c[b]=(c[b]-c[b^(1<<i)])%p
    return c


def zeta(c,n,p):
    a=list(c)
    for i in range(n):
        for b in range(1<<n):
            if b>>i&1: a[b]=(a[b]+a[b^(1<<i)])%p
    return a


def check_groups():
    count=0; maxdeg={}
    for p in (2,3):
        n=9; group=list(product(range(p),repeat=3))
        for _ in range(12):
            word=[(RNG.randrange(n),RNG.choice(group),RNG.choice(group)) for _ in range(30)]
            target=RNG.choice(group); vals=[]; entries=[[],[],[]]
            for b in range(1<<n):
                a=(0,0,0)
                for i,u,v in word: a=ut3mul(a,v if b>>i&1 else u,p)
                vals.append(int(a==target))
                for j in range(3): entries[j].append(a[j])
            for j,d in enumerate((1,1,2)):
                c=mobius(entries[j],n,p)
                assert all(b.bit_count()<=d for b,a in enumerate(c) if a)
            c=mobius(vals,n,p); deg=max((b.bit_count() for b,a in enumerate(c) if a),default=0)
            assert deg<=4*(p-1)
            assert zeta(c,n,p)==vals
            maxdeg[p]=max(maxdeg.get(p,0),deg); count+=1
    return count,maxdeg


def mulmat(A,B,p):
    return [[sum(A[i][k]*B[k][j] for k in range(len(A)))%p for j in range(len(A))] for i in range(len(A))]


def check_triangular():
    """Check the matrix-index-path coefficient filter with nonzero diagonals.
    Uses random upper-triangular invertibles, not just p-groups."""
    count=0
    for p in (2,3,5):
        for _ in range(10):
            n,h,ell=4,3,7
            def tri():
                return [[0 if j<i else RNG.randrange(1,p) if i==j else RNG.randrange(p) for j in range(h)] for i in range(h)]
            word=[(RNG.randrange(n),tri(),tri()) for _ in range(ell)]
            # Linear functional reads entry (0,h-1); enough to test path expansion.
            P={b:RNG.randrange(1,p) for b in range(1<<n) if RNG.random()<.6}
            out={}
            for path in product(range(h),repeat=ell-1):
                path=(0,)+path+(h-1,)
                if any(i>j for i,j in zip(path,path[1:])): continue
                w=[[1,1] for _ in range(n)]; strict=[]
                for k,(i,A,B) in enumerate(word):
                    r,t=path[k:k+2]
                    if r==t:
                        w[i][0]=w[i][0]*A[r][t]%p; w[i][1]=w[i][1]*B[r][t]%p
                    else: strict.append((i,A[r][t],B[r][t]))
                scaled={}
                for b,a in P.items():
                    for i in range(n): a=a*w[i][(b>>i)&1]%p
                    scaled[b]=a
                truth=[]
                for b in range(1<<n):
                    a=1
                    for i,u,v in strict: a=a*(v if b>>i&1 else u)%p
                    truth.append(a)
                f=filter_mobius(scaled,n,truth,p,len(strict))
                for b,a in f.items(): out[b]=(out.get(b,0)+a)%p
            expected={}
            for b,a in P.items():
                M=[[int(i==j) for j in range(h)] for i in range(h)]
                for i,A,B in word: M=mulmat(M,B if b>>i&1 else A,p)
                if a*M[0][h-1]%p: expected[b]=a*M[0][h-1]%p
            assert {b:a for b,a in out.items() if a}==expected
            count+=1
    return count


def check_design():
    # GF(8), binary modulus X^3+X+1; N=16, graph sets of size m^2=4,
    # polynomials of degree <2. Test actual intersection bound.
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1; a<<=1
            if a&8:a^=0b1011
        return r
    S=[{(j,(i%8)^mul(i//8,j)) for j in range(4)} for i in range(16)]
    for a,b in combinations(S,2): assert len(a&b)<=1
    return len(list(combinations(S,2)))


def check_root():
    # Truncated constant-derivative iteration for Q=(z-h)^e*(1+y+z).
    # Choose h(0)=0, so derivative of Hasse order e-1 is e !=0.
    # Test in small characteristic and with repeated separable roots.
    from math import comb
    count=0
    for p in (2,3,5,7):
        for e in range(1,p):
            m=5
            def add(a,b): return [(x+y)%p for x,y in zip(a,b)]
            def neg(a): return [-x%p for x in a]
            def scale(a,c): return [x*c%p for x in a]
            def mul(a,b): return [sum(a[i]*b[k-i] for i in range(k+1))%p for k in range(m+1)]
            def c(a): return [a%p]+[0]*m
            y=[0,1]+[0]*(m-1)
            h=[0]+[RNG.randrange(p) for _ in range(m)]
            # Form Q as a list of z-coefficients, then apply Hasse derivative.
            Q=[c(1)]
            for _ in range(e):
                T=[c(0) for _ in range(len(Q)+1)]
                for j,a in enumerate(Q):
                    T[j]=add(T[j],mul(a,neg(h))); T[j+1]=add(T[j+1],a)
                Q=T
            T=[c(0) for _ in range(len(Q)+1)]
            for j,a in enumerate(Q):
                T[j]=add(T[j],mul(a,add(c(1),y))); T[j+1]=add(T[j+1],a)
            J=[scale(T[j],comb(j,e-1)) for j in range(e-1,len(T))]
            w=c(0); inv=pow(e,-1,p)
            for _ in range(m):
                v=c(0)
                for a in reversed(J): v=add(mul(v,w),a)
                w=add(w,scale(v,-inv))
            assert w==h,(p,e,h,w)
            count+=1
    return count


if __name__=='__main__':
    print('Exact finite checks; seed = 20261202')
    print('Truncated Schur Pfaffian vs signed matching expansion:',check_pf(),'cases')
    print('Switch compiler, pins, coefficient filter, and evaluation:',check_network(),'cases')
    cases,degs=check_groups()
    print('Repeated-read UT_3 group-program degree and inversion:',cases,'cases; max degrees',degs)
    print('Triangular path filter vs direct matrix-product functional:',check_triangular(),'cases')
    print('Binary-field design intersection checks:',check_design(),'pairs')
    print('Hasse derivative and truncated root iteration:',check_root(),'cases')
    print('All checks passed. These finite examples do not establish the imported hardness or the asymptotic hitting property.')
