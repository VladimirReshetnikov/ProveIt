"""Reference static backends for extraspecial groups, independently testable.
Odd characteristic uses Walsh transforms and schoolbook matrix multiplication;
characteristic two uses ranked subset convolution (no fast-MM premise).
"""
from forkconvolve import ExtraSpecial2

def walsh(a,p):
    a=list(a); h=1
    while h<len(a):
        for s in range(0,len(a),2*h):
            for j in range(s,s+h):
                x,y=a[j],a[j+h]; a[j]=(x+y)%p; a[j+h]=(x-y)%p
        h*=2
    return a

def xor_odd(a,b,p):
    A=walsh(a,p); B=walsh(b,p); c=walsh([x*y%p for x,y in zip(A,B)],p)
    inv=pow(len(a),-1,p)
    return [x*inv%p for x in c]

def extraspecial_odd(g,f,h,p):
    assert isinstance(g,ExtraSpecial2) and p%2
    d=g.d; D=d*d
    f0=[(f[i]+f[i+D])%p for i in range(D)]
    f1=[(f[i]-f[i+D])%p for i in range(D)]
    h0=[(h[i]+h[i+D])%p for i in range(D)]
    h1=[(h[i]-h[i+D])%p for i in range(D)]
    u=xor_odd(f0,h0,p)
    def matrix(v):
        M=[[0]*d for _ in range(d)]
        for x in range(d):
            W=walsh([v[x+d*y] for y in range(d)],p)
            for t in range(d): M[t^x][t]=W[t]
        return M
    A=matrix(f1); B=matrix(h1)
    C=[[sum(A[i][k]*B[k][j] for k in range(d))%p for j in range(d)] for i in range(d)]
    v=[0]*D; inv=pow(d,-1,p)
    for x in range(d):
        W=walsh([C[t^x][t] for t in range(d)],p)
        for y in range(d): v[x+d*y]=W[y]*inv%p
    half=pow(2,-1,p)
    return tuple([(a+b)*half%p for a,b in zip(u,v)]+[(a-b)*half%p for a,b in zip(u,v)])

def superset_zeta(a,k):
    a=list(a)
    for i in range(k):
        bit=1<<i
        for s in range(1<<k):
            if not s&bit: a[s]^=a[s|bit]
    return a

def subset_zeta(a,k):
    a=list(a)
    for i in range(k):
        bit=1<<i
        for s in range(1<<k):
            if s&bit: a[s]^=a[s^bit]
    return a

def xor_two(a,b,k):
    D=1<<k; a=superset_zeta(a,k); b=superset_zeta(b,k)
    A=[subset_zeta([a[s] if s.bit_count()==r else 0 for s in range(D)],k) for r in range(k+1)]
    B=[subset_zeta([b[s] if s.bit_count()==r else 0 for s in range(D)],k) for r in range(k+1)]
    out=[0]*D
    for r in range(k+1):
        Z=[0]*D
        for j in range(r+1):
            for s in range(D): Z[s]^=A[j][s]&B[r-j][s]
        C=subset_zeta(Z,k)
        for s in range(D):
            if s.bit_count()==r: out[s]=C[s]
    return superset_zeta(out,k)

def extraspecial_two(g,f,h):
    d=g.d; D=d*d; k=2*g.m
    F=[(f[i]^f[i+D])&1 for i in range(D)]; H=[f[i+D]&1 for i in range(D)]
    G=[(h[i]^h[i+D])&1 for i in range(D)]; J=[h[i+D]&1 for i in range(D)]
    P=xor_two(F,G,k); Q=[a^b for a,b in zip(xor_two(F,J,k),xor_two(H,G,k))]
    for i in range(g.m):
        A=[F[s] if s&(1<<(g.m+i)) else 0 for s in range(D)]
        B=[G[s] if s&(1<<i) else 0 for s in range(D)]
        Q=[a^b for a,b in zip(Q,xor_two(A,B,k))]
    return tuple([a^b for a,b in zip(P,Q)]+Q)
