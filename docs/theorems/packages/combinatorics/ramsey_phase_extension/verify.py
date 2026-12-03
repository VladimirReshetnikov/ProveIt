#!/usr/bin/env python3
"""Exact modular checks of cycle supports, commutators and sample rank witnesses."""
from itertools import combinations
import numpy as np
from pathlib import Path
P=1000003
rng=np.random.default_rng(20261202)
def edges(z):return {tuple(sorted((a,b))) for a,b in zip(z,z[1:]+z[:1])}
def odd_cycles(n):
    m=(n-1)//2;out=[]
    for i in range(m):
        z=[i]
        for j in range(1,m):z += [(i-j)%(2*m),(i+j)%(2*m)]
        out.append([2*m]+z+[(i-m)%(2*m)])
    assert set.union(*(edges(z) for z in out))==set(combinations(range(n),2))
    assert sum(len(edges(z)) for z in out)==n*(n-1)//2
    return out
def supports(n,c):
    if n%2:return odd_cycles(n)[:c-1]
    m=(n-2)//2;match={(i,i+m) for i in range(m)};out=[]
    for z in odd_cycles(n-1)[:c-1]:
        common=edges(z)&match;assert len(common)==1;edge=next(iter(common));w=[]
        for a,b in zip(z,z[1:]+z[:1]):
            w.append(a)
            if tuple(sorted((a,b)))==edge:w.append(n-1)
        out.append(w)
    return out
def eliminate(M,ncols=None):
    M=np.array(M,dtype=np.int64,copy=True)%P;r=0
    if ncols is None:ncols=M.shape[1]
    for j in range(ncols):
        nz=np.flatnonzero(M[r:,j])
        if not len(nz):continue
        i=r+int(nz[0]);M[[r,i]]=M[[i,r]]
        M[r,j:]=(M[r,j:]*pow(int(M[r,j]),-1,P))%P
        ids=np.flatnonzero(M[r+1:,j])+r+1
        M[ids,j:]=(M[ids,j,None]*(-M[r,j:])+M[ids,j:])%P
        r+=1
        if r==M.shape[0]:break
    return M,r
def rank(M):return eliminate(M)[1]
def check_cycles(n,c):
    cs=supports(n,c);taken=set()
    for z in cs:
        assert sorted(z)==list(range(n));e=edges(z);assert not taken&e;taken|=e
    rem=set(combinations(range(n),2))-taken;colors={0:0};queue=[0];odd=False
    for a in queue:
        for u,v in rem:
            if a not in (u,v):continue
            b=v if a==u else u
            if b not in colors:colors[b]=1-colors[a];queue.append(b)
            elif colors[b]==colors[a]:odd=True
    assert len(colors)==n and odd
    H=(np.eye(n,dtype=np.int64)-pow(n,-1,P)*np.ones((n,n),dtype=np.int64))%P
    V=[]
    for i in range(n-1):
        a=np.zeros(n,dtype=np.int64);a[i]=1;a[-1]=-1
        V.append(((H@np.diag(a)%P)@H)%P)
    cols=[x.flatten() for x in V]
    for z in cs:
        C=np.zeros((n,n),dtype=np.int64)
        for a,b in zip(z,z[1:]+z[:1]):C[a,b]=1;C[b,a]=-1
        assert np.all(C.sum(axis=1)==0)
        cols += [((C@x-x@C)%P).flatten() for x in V]
    r=rank(np.stack(cols,axis=1));assert r==c*(n-1);return r
def chart(a,b):
    z=(1+int(a@a))%P;assert z;iz=pow(z,-1,P);dot=a@b%P
    x=np.r_[2*a*iz%P,(1-2*iz)%P]
    v=np.vstack([(2*iz*b-4*((a[:,None]*dot)%P)*(iz*iz%P))%P,(4*dot*(iz*iz%P))%P])
    assert int(x@x)%P==1 and np.all(x@v%P==0);return x,v
def sample(d,k,c):
    G=d*(d+1)//2;D=d*(d+3)//2;s=D+c
    aa=rng.integers(-99,100,(s,d-1),dtype=np.int64);BB=rng.integers(-99,100,(s,d-1,k),dtype=np.int64)
    pairs=list(combinations(range(d+1),2));mon=[(i,j) for i in range(k) for j in range(i,k)]
    S=[];K=[];e=[];pp=[]
    for a,b in zip(aa,BB):
        x,v=chart(a,b);p=np.r_[1,x];w=np.vstack([np.zeros((1,k),dtype=np.int64),v]);pp.append(p)
        S.append(list(x*x%P)+[2*p[i]*p[j]%P for i,j in pairs])
        K.append(np.stack([(p[i]*w[j]-p[j]*w[i])%P for i,j in pairs],axis=1).flatten())
        e.append([(int(v[:,i]@v[:,j])*(pow(2,-1,P) if i==j else 1))%P for i,j in mon])
    assert len({tuple(a) for a in pp})==s and rank(pp)==d+1
    M,r=eliminate(np.column_stack([S,K,e]),D);assert r==D
    A=M[D:,D:D+k*G].reshape(c,k,G);b=M[D:,D+k*G:].T.flatten()
    L=np.zeros((c*len(mon),k*G),dtype=np.int64)
    for m,(i,j) in enumerate(mon):
        L[m*c:(m+1)*c,j*G:(j+1)*G]=A[:,i,:]
        if i!=j:L[m*c:(m+1)*c,i*G:(i+1)*G]=A[:,j,:]
    r=rank(L);aug=rank(np.column_stack([L,b]));assert r==min(L.shape);assert aug==r+(L.shape[0]>L.shape[1])
    return L.shape,r,aug,aa,BB
def main():
    print(f'prime={P}; seed=20261202; exact modular arithmetic')
    for d in range(4,25):
        c=d//2;r=check_cycles(d+1,c);print(f'd={d}, c={c}: commutator rank {r} OK')
    witness={}
    for d,k in [(7,18),(8,18),(9,22)]:
        c=d*(d+1)//(k+1)
        for cc in [c,c+1]:
            shape,r,a,aa,BB=sample(d,k,cc);print(f'd={d}, k={k}, c={cc}: L {shape}, rank={r}, augmented={a} OK',flush=True)
            witness[f'a_{d}_{k}_{cc}']=aa;witness[f'B_{d}_{k}_{cc}']=BB
    np.savez_compressed(Path(__file__).with_name('sample_witnesses.npz'),**witness)
    print('All exact checks passed. Finite checks supplement the uniform proof.')
if __name__=='__main__':main()
