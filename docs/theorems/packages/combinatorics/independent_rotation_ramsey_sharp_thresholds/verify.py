#!/usr/bin/env python3
"""Exact certificates for paper.tex. Python standard library only.
Run without -O (assertions enforce the certificates).
All matrix computations are over F_p; nonzero minors lift to Q.
"""
from itertools import combinations, product
from math import isqrt
P=1000000007

def rref(M,p=P):
    A=[list(map(lambda x:x%p,r)) for r in M]; m=len(A); n=len(A[0]); j=0; piv=[]
    for c in range(n):
        i=next((i for i in range(j,m) if A[i][c]),None)
        if i is None: continue
        A[j],A[i]=A[i],A[j]; a=A[j]; v=pow(a[c],-1,p); a[:]=[x*v%p for x in a]
        for i in range(m):
            if i==j: continue
            b=A[i]; v=b[c]
            if v: b[:]=[(x-v*y)%p for x,y in zip(b,a)]
        piv.append(c);j+=1
        if j==m: break
    return A,piv

def null(M,p=P):
    A,piv=rref(M,p); n=len(A[0]);out=[]
    for c in range(n):
        if c in piv: continue
        v=[0]*n;v[c]=1
        for i,j in enumerate(piv):v[j]=-A[i][c]%p
        out.append(v)
    return out

def data(k):
    e=[tuple(int(i==j) for i in range(k)) for j in range(k)]; z=(0,)*k
    D=[z]+e+[tuple(-v for v in x) for x in e]; Q={tuple(x+y for x,y in zip(a,b)) for a in D for b in D}
    E={q:[] for q in Q}
    for i in range(k): E[z].append(e[i])
    for i in range(k):
        for s in (1,-1):E[tuple(s*v for v in e[i])].append(e[i])
    for i,j in combinations(range(k),2):
        for s,t in product((1,-1),repeat=2):
            E[tuple(s*a+t*b for a,b in zip(e[i],e[j]))].append(tuple(s*a-t*b for a,b in zip(e[i],e[j])))
    return sorted(Q),E

def ind(k): return [(i,j) for i in range(k) for j in range(i,k)]
def reduced(k,S,x):
    Q,E=data(k); pairs=ind(k); nodes={q:prodmod(x,q) for q in Q}; assert len(set(nodes.values()))==len(Q)
    vec={q:[pow(nodes[q],n,P) for n in S] for q in Q}; z=(0,)*k
    N=null(list(vec.values())+[S]); d=len(N)
    assert d == len(S)-len(Q)-1
    rows=[]
    for q in Q:
        if q==z:continue
        der=[sum(a*n*v for a,n,v in zip(b,S,vec[q]))%P for b in N]
        for v in E[q]:
            for i in range(k):
                row=[0]*(len(pairs)*d)
                for j,c in enumerate(v):
                    if c:
                        pos=pairs.index(tuple(sorted((i,j))))*d
                        for l,a in enumerate(der): row[pos+l]=c*a%P
                rows.append(row)
    return len(rows),len(rows[0]),len(rref(rows)[1])

def prodmod(x,q):
    y=1
    for a,b in zip(x,q):y=y*pow(a,b,P)%P
    return y



def determinant(A,p=P):
    A=[list(r) for r in A]; n=len(A); val=1
    if not n:return 1
    for c in range(n):
        i=next((i for i in range(c,n) if A[i][c]),None)
        if i is None:return 0
        if i!=c:A[c],A[i]=A[i],A[c];val=-val
        v=A[c][c]%p;val=val*v%p;u=pow(v,-1,p);r=A[c]
        for i in range(c+1,n):
            a=A[i];f=a[c]*u%p
            if f:
                a[c]=0
                for j in range(c+1,n):a[j]=(a[j]-f*r[j])%p
    return val%p

def offdiag(k,a,d):
    pairs=list(combinations(range(k),2));rows=[];N=len(pairs)*d
    for i,j in pairs:
        for l in range(k):
            if l in (i,j):continue
            for sign in (1,-1):
                x=(a[i]+sign*a[j])**2%P
                row=[0]*N
                for v,sgn in [(i,1),(j,-sign)]:
                    h=pairs.index(tuple(sorted((v,l))));f=(x-a[v]**2)*(x-a[l]**2)%P
                    for u in range(d):row[h*d+u]=sgn*f*pow(x,u,P)%P
                rows.append(row)
    return rows

def lag0(x,ns):
    val=1
    for y in ns:
        if y!=x:val=val*(-y)*pow(x-y,-1,P)%P
    return val

def trace(k,a,d):
    pairs=list(combinations(range(k),2));ns=[[a[i]**2%P]+[(a[i]+sgn*a[j])**2%P for j in range(k) if j!=i for sgn in (1,-1)] for i in range(k)]
    row=[0]*(len(pairs)*d)
    for h,(i,j) in enumerate(pairs):
        for sgn in (1,-1):
            x=(a[i]+sgn*a[j])**2%P
            f=sgn*(lag0(x,ns[i])+lag0(x,ns[j]))*(x-a[i]**2)*(x-a[j]**2)%P
            for u in range(d):row[h*d+u]=(row[h*d+u]+f*pow(x,u,P))%P
    return row

def certificate(k):
    a=[10**i for i in range(k)];Q,E=data(k); nodes=[sum(i*j for i,j in zip(a,q))%P for q in Q];assert len(set(nodes))==len(nodes)
    d=2*k-4; M=offdiag(k,a,d);n=len(M); det=determinant(M); assert det
    # one free high coefficient at a time; append trace row and one chosen extra column
    A=offdiag(k,a,d+1);T=trace(k,a,d+1);A.append(T)
    cols=[h*(d+1)+u for h in range(k*(k-1)//2) for u in range(d)]
    c=d # the highest-degree coefficient of the first pair
    det2=determinant([[r[j] for j in cols+[c]] for r in A]);
    assert det2
    return k,n,det,0,det2


EXPECTED = [
    (2,0,1,0,850048491),
    (3,6,962694205,0,874947393),
    (4,24,593769731,0,856456126),
    (5,60,655850050,0,345221012),
    (6,120,254100445,0,696429310),
    (7,210,33757843,0,537534480),
    (8,336,44028416,0,448764934),
    (9,504,386350929,0,344060423),
    (10,720,950003054,0,529215671),
    (11,990,914827858,0,962636705),
]

def main():
    assert P>1 and all(P%d for d in range(2,isqrt(P)+1))
    print(f"Prime verified by trial division: {P}", flush=True)
    print("Additive certificates: k, size, determinant, extra pair, augmented determinant",flush=True)
    for expected in EXPECTED:
        got=certificate(expected[0]); assert got==expected, (got,expected)
        print(*got,sep=", ",flush=True)
    print("Interior-deletion certificates: k, removed index, rows, columns, rank",flush=True)
    for k,x in [(2,[2,3]),(3,[2,3,5])]:
        Q=2*k*k+2*k+1; g=Q+4*k-3
        for j in range(1,g+1):
            S=[i for i in range(g+2) if i!=j]
            rows,cols,rank=reduced(k,S,x)
            assert rows==2*k**3 and cols==k*(k+1)//2*(4*k-3) and rank==cols
            print(k,j,rows,cols,rank,sep=", ",flush=True)
    print("PASS: all 10 additive determinant pairs and all 52 deletion ranks.",flush=True)

if __name__=='__main__':
    main()
