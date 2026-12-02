"""Exact small-instance implementation of the reductions, NOT a fast oracle.

All functions use integer arithmetic; entry queries are ordinary dot products.
Small tunable block and heavy thresholds exercise both algorithm branches.
"""
from collections import defaultdict
from math import isqrt

def zeros(n): return [[0]*n for _ in range(n)]
def matmul(A,B):
    n=len(A); return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
def dot_entries(X,Y,W):
    return {(i,j):sum(a*b for a,b in zip(X[i], (row[j] for row in Y))) for i,j in W}
def primes(d):
    return [p for p in range(max(2,(d+1)//2),d+1) if all(p%k for k in range(2,isqrt(p)+1))] or [2]

def residue_counts(A,B,C,p):
    """Reference of polynomial-ring multiplication; compute relevant coefficients."""
    n=len(A); return [[sum((A[i][k]+B[k][j]-C[i][j])%p==0 for k in range(n)) for j in range(n)] for i in range(n)]

def pivots(A,B,C,d=4,h=2):
    n=len(A); d=max(2,d); h=max(1,min(d,h))
    p=min(primes(d),key=lambda p:(sum(map(sum,residue_counts(A,B,C,p))),p))
    groups=[[] for _ in range(p)]
    for i in range(n):
        for j in range(n): groups[C[i][j]%p].append((i,j))
    cert=[]; stats={'p':p,'failed':0,'successful':0,'scanned':0,'false_positives':0}
    stats['false_positives']=sum(0!=(A[i][k]+B[k][j]-C[i][j]) and (A[i][k]+B[k][j]-C[i][j])%p==0 for i in range(n) for k in range(n) for j in range(n))
    for start in range(0,n,d):
        J=list(range(start,min(n,start+d))); P=[[None]*n for _ in range(n)]
        for a in range(0,len(J),h):
            L=J[a:a+h]; coords=[(k,s) for k in L for s in range(p)]
            X=[[int(A[i][k]%p==s) for k,s in coords] for i in range(n)]
            for t,W in enumerate(groups):
                if not W: continue
                Y=[[int((t-B[k][j])%p==s) for j in range(n)] for k,s in coords]
                hits=dot_entries(X,Y,W)
                for (i,j),hit in hits.items():
                    if P[i][j] is not None or not hit: continue
                    found=False
                    for k in L:
                        stats['scanned']+=1
                        if A[i][k]+B[k][j]==C[i][j]:
                            P[i][j]=k; found=True; break
                    stats['successful' if found else 'failed']+=1
        cert.append((J,P))
    assert stats['failed']<=stats['false_positives']
    assert stats['successful']<=n*n*len(cert)
    assert stats['scanned']<=h*(stats['failed']+stats['successful'])
    return cert,stats

def aggregate(A,B,U,V,cert,T=2,with_stats=False):
    n=len(A); out=zeros(n); heavy=light=0
    for J,P in cert:
        groups=defaultdict(list)
        for i in range(n):
            for j in range(n):
                if P[i][j] is not None: groups[P[i][j]].append((i,j))
        for r,W in groups.items():
            Xcols=[]; Y=[]
            for k in J:
                left=defaultdict(list);right=defaultdict(list)
                for i in range(n): left[A[i][k]-A[i][r]].append(i)
                for j in range(n): right[B[r][j]-B[k][j]].append(j)
                for s in left.keys() | right.keys():
                    I=left.get(s,[]); K=right.get(s,[])
                    if len(I)>T or len(K)>T:
                        heavy+=1
                        x=[0]*n;y=[0]*n
                        for i in I:x[i]=U[i][k]
                        for j in K:y[j]=V[k][j]
                        Xcols.append(x);Y.append(y)
                    else:
                        for i in I:
                            for j in K:
                                if P[i][j]==r:
                                    light+=1;out[i][j]+=U[i][k]*V[k][j]
            if Xcols:
                X=list(zip(*Xcols))
                for (i,j),value in dot_entries(X,Y,W).items():out[i][j]+=value
    return (out,{'heavy_coordinates':heavy,'light_hits':light}) if with_stats else out

def equality(A,B,C,U,V,d=4,h=2,T=2):
    cert,_=pivots(A,B,C,d,h)
    return aggregate(A,B,U,V,cert,T)

def greater(A,B,C,U,V,d=4,h=2,T=2):
    n=len(A); M=max(abs(v) for Q in (A,B,C) for row in Q for v in row)
    AA=[[v+M for v in row] for row in A]
    BB=[[v+M for v in row] for row in B]
    CC=[[v+2*M for v in row] for row in C]
    L=max(v.bit_length() for Q in (AA,BB,CC) for row in Q for v in row)
    out=zeros(n)
    for ell in range(L):
        A1=[[v>>(ell+1) for v in row] for row in AA]
        B1=[[v>>(ell+1) for v in row] for row in BB]
        C1=[[v>>(ell+1) for v in row] for row in CC]
        cert,_=pivots(A1,B1,C1,d,h)
        for u,v in [(0,1),(1,0),(1,1)]:
            U1=[[U[i][k] if (AA[i][k]>>ell)&1==u else 0 for k in range(n)] for i in range(n)]
            V1=[[V[k][j] if (BB[k][j]>>ell)&1==v else 0 for j in range(n)] for k in range(n)]
            part=aggregate(A1,B1,U1,V1,cert,T)
            for i in range(n):
                for j in range(n):
                    if u+v>((CC[i][j]>>ell)&1):out[i][j]+=part[i][j]
    return out

def quantile(A,B,U,V,R):
    n=len(A); total=matmul(U,V)
    M=max(abs(v) for Q in (A,B) for row in Q for v in row)
    lo=[[-2*M]*n for _ in range(n)]; hi=[[2*M]*n for _ in range(n)]
    valid=[[1<=R[i][j]<=total[i][j] for j in range(n)] for i in range(n)]
    while any(valid[i][j] and lo[i][j]<hi[i][j] for i in range(n) for j in range(n)):
        C=[[(lo[i][j]+hi[i][j])//2 for j in range(n)] for i in range(n)]
        gt=greater(A,B,C,U,V)
        for i in range(n):
            for j in range(n):
                if valid[i][j] and lo[i][j]<hi[i][j]:
                    if total[i][j]-gt[i][j]>=R[i][j]:hi[i][j]=C[i][j]
                    else:lo[i][j]=C[i][j]+1
    return [[lo[i][j] if valid[i][j] else None for j in range(n)] for i in range(n)]

def pair_sum(a,b,m):
    da,za=a;db,zb=b
    if da is None:return b
    if db is None:return a
    if da<db:return a
    if db<da:return b
    return da,(za+zb)%m

def path_product(X,Y,m):
    n=len(X)
    A=[[d if d is not None else 0 for d,z in row] for row in X]
    B=[[d if d is not None else 0 for d,z in row] for row in Y]
    I=[[int(d is not None) for d,z in row] for row in X]
    J=[[int(d is not None) for d,z in row] for row in Y]
    U=[[z if d is not None else 0 for d,z in row] for row in X]
    V=[[z if d is not None else 0 for d,z in row] for row in Y]
    D=quantile(A,B,I,J,[[1]*n for _ in range(n)])
    C=[[d if d is not None else 0 for d in row] for row in D]
    Z=equality(A,B,C,U,V)
    return [[(D[i][j],Z[i][j]%m if D[i][j] is not None else 0) for j in range(n)] for i in range(n)]

def paths(n,edges,W,m):
    E=[[(None,0) for _ in range(n)] for _ in range(n)]
    S=[[(0,1%m) if i==j else (None,0) for j in range(n)] for i in range(n)]
    for (i,j),(w,x) in edges.items():E[i][j]=(w,x%m)
    l=1
    while l<n:
        ES=path_product(E,S,m)
        S=[[pair_sum(S[i][j],ES[i][j],m) for j in range(n)] for i in range(n)]
        E=path_product(E,E,m);l*=2
    D=[[d for d,z in row] for row in S]; Z=[[z for d,z in row] for row in S]
    A=[[D[s][u] if D[s][u] is not None else 0 for s in range(n)] for u in range(n)]
    B=[[-d if d is not None else 0 for d in row] for row in D]
    U=[[Z[s][u] if D[s][u] is not None else 0 for s in range(n)] for u in range(n)]
    V=[[W[s][t]%m if D[s][t] is not None else 0 for t in range(n)] for s in range(n)]
    H=equality(A,B,B,U,V)  # target matrix -D[u,t]
    H=[[H[u][t]%m if D[u][t] is not None else 0 for t in range(n)] for u in range(n)]
    A=[[d if d is not None else 0 for d in row] for row in D]
    B=[[-D[v][t] if D[v][t] is not None else 0 for v in range(n)] for t in range(n)]
    V=[[Z[v][t] if D[v][t] is not None else 0 for v in range(n)] for t in range(n)]
    C=[[edges[(u,v)][0] if (u,v) in edges else 0 for v in range(n)] for u in range(n)]
    G=equality(A,B,C,H,V)
    return D,Z,{(u,v):G[u][v]%m for u,v in edges}
