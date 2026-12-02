from random import Random
from itertools import product
from math import prod
from reference import *

rng=Random(20261202)
def matrix(n,low,high):return [[rng.randint(low,high) for _ in range(n)] for _ in range(n)]
def brute(A,B,C,U,V,op):
    n=len(A)
    return [[sum(U[i][k]*V[k][j] for k in range(n) if op(A[i][k]+B[k][j],C[i][j])) for j in range(n)] for i in range(n)]
# Verify unique positive crossing exhaustively for all triples of five-bit values.
for a,b,c in product(range(32),repeat=3):
    crossings=sum(((a>>(l+1))+(b>>(l+1))-(c>>(l+1))==0) and (((a>>l)&1)+((b>>l)&1)>((c>>l)&1)) for l in range(5))
    assert crossings==int(a+b>c)
print('Carry identity: 32,768 exhaustive triples passed.')

heavy=light=false=0
for case in range(120):
    n=rng.randint(2,9);d=rng.randint(2,6);h=rng.randint(1,d);T=rng.randint(1,4)
    A=matrix(n,-7,7);B=matrix(n,-7,7);C=matrix(n,-10,10)
    if case%5==0:A=zeros(n);B=zeros(n);C=zeros(n) # maximal true ties
    U=matrix(n,-6,6);V=matrix(n,-6,6)
    cert,stats=pivots(A,B,C,d,h);false+=stats['failed']
    for J,P in cert:
        for i,j in product(range(n),repeat=2):
            expect=[k for k in J if A[i][k]+B[k][j]==C[i][j]]
            assert P[i][j] in expect if expect else P[i][j] is None
    ans,counts=aggregate(A,B,U,V,cert,T,True)
    heavy+=counts['heavy_coordinates'];light+=counts['light_hits']
    assert ans==brute(A,B,C,U,V,lambda a,b:a==b)
    U=matrix(n,-5,5);V=matrix(n,-5,5)
    assert aggregate(A,B,U,V,cert,T)==brute(A,B,C,U,V,lambda a,b:a==b)
    assert greater(A,B,C,U,V,d,h,T)==brute(A,B,C,U,V,lambda a,b:a>b)
assert heavy>0 and light>0 and false>0
print(f'120 randomized/adversarial certificate, reuse, signed equality and comparison cases passed. Heavy coordinates={heavy}; light hits={light}; failed modular scans={false}.')

for _ in range(40):
    n=rng.randint(2,6);A=matrix(n,-9,9);B=matrix(n,-9,9);U=matrix(n,0,3);V=matrix(n,0,3);R=matrix(n,0,30)
    exp=[]
    for i in range(n):
        row=[]
        for j in range(n):
            values=sorted(s for k in range(n) for s in [A[i][k]+B[k][j]]*(U[i][k]*V[k][j]))
            row.append(values[R[i][j]-1] if 1<=R[i][j]<=len(values) else None)
        exp.append(row)
    assert quantile(A,B,U,V,R)==exp
print('40 weighted quantile cases passed, including invalid ranks and zero masses.')

def brute_paths(n,edges,W,m):
    best=[[None]*n for _ in range(n)]; found=[[[] for _ in range(n)] for _ in range(n)]
    outgoing=[[] for _ in range(n)]
    for (u,v),(w,x) in edges.items():outgoing[u].append((v,w,x))
    def dfs(s,u,seen,dist,path):
        if best[s][u] is None or dist<best[s][u]:best[s][u]=dist;found[s][u]=[path]
        elif dist==best[s][u]:found[s][u].append(path)
        for v,w,x in outgoing[u]:
            if v not in seen:dfs(s,v,seen|{v},dist+w,path+[(u,v)])
    for s in range(n):dfs(s,s,{s},0,[])
    Z=zeros(n); G={e:0 for e in edges}
    for s,t in product(range(n),repeat=2):
        for P in found[s][t]:
            Z[s][t]=(Z[s][t]+prod(edges[e][1] for e in P))%m
            for e in P:G[e]=(G[e]+W[s][t]*prod(edges[f][1] for f in P if f!=e))%m
    return best,Z,G

for case in range(30):
    n=rng.randint(2,5);m=rng.choice([2,4,5,6,11,17]);W=matrix(n,-4,4)
    edges={(u,v):(rng.randint(1,4),rng.randint(0,m-1)) for u,v in product(range(n),repeat=2) if u!=v and rng.random()<.55}
    if case==0: # two tied shortest paths, one with zero label
        n=4;m=6;W=[[1]*4 for _ in range(4)];edges={(0,1):(1,0),(0,2):(1,2),(1,3):(1,3),(2,3):(1,1)}
    assert paths(n,edges,W,m)==brute_paths(n,edges,W,m),(n,edges,W,m)
print('30 path partition/gradient cases passed against enumeration of simple paths (including composite moduli and zero edge labels).')
print('All reference tests passed. The fast upstream oracle is not implemented or benchmarked.')
