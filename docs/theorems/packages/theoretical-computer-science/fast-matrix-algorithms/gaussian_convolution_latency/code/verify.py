#!/usr/bin/env python3
"""Exact finite checks for the research note; not a fast Fourier implementation.

Arithmetic is in F_65537. Naive DFTs check the spectral blocking identity.
No finite computation here verifies the imported or new asymptotic bounds.
"""
import argparse
import json
import random
from pathlib import Path

P = 65537
GEN = 3

def root(n):
    assert (P - 1) % n == 0
    w = pow(GEN, (P - 1) // n, P)
    assert pow(w, n, P) == 1 and (n == 1 or pow(w, n // 2, P) != 1)
    return w

def dft(x, inverse=False):
    n = len(x)
    w = root(n)
    if inverse:
        w = pow(w, -1, P)
    y = [sum(v * pow(w, i*j, P) for i,v in enumerate(x)) % P for j in range(n)]
    return [(v * pow(n, -1, P)) % P for v in y] if inverse else y

def transform_block(x):
    return dft(x + [0] * len(x))

def conv(x, h):
    return [sum(x[i]*h[t-i] for i in range(t+1)) % P for t in range(len(x))]

def inverse_kernel(h):
    assert h[0] == 1
    g = [1]
    for t in range(1,len(h)):
        g.append(-sum(h[i]*g[t-i] for i in range(1,t+1)) % P)
    return g

def matmul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) % P for col in zip(*B)] for row in A]

def rank(A):
    A = [row[:] for row in A]
    if not A: return 0
    r=0
    for j in range(len(A[0])):
        pivot = next((i for i in range(r,len(A)) if A[i][j] % P),None)
        if pivot is None: continue
        A[r], A[pivot] = A[pivot], A[r]
        inv = pow(A[r][j],-1,P)
        A[r]=[(v*inv)%P for v in A[r]]
        for i in range(r+1,len(A)):
            f=A[i][j]
            if f: A[i]=[(v-f*w)%P for v,w in zip(A[i],A[r])]
        r+=1
        if r==len(A): break
    return r

def toeplitz(h):
    return [[h[t-i] if i<=t else 0 for i in range(len(h))] for t in range(len(h))]

class Online:
    """Consumes one coefficient per push, emits its output before returning.
    Small balanced blocks for testing; the paper's unbalanced choice is for costs.
    """
    def __init__(self,h):
        self.h = h[:]
        self.n = len(h)
        assert self.n and self.n & (self.n-1)==0
        self.x = []
        self.index = 0
        if self.n<=2: return
        ell=self.n.bit_length()-1
        self.b = 2**(ell//2)
        self.q = self.n//self.b
        self.H = [transform_block(h[i:i+self.b]) for i in range(0,self.n,self.b)]
        self.children = [Online([self.H[j][f] for j in range(1,self.q)]+[0]) for f in range(2*self.b)]
        self.local = Online(h[:self.b])
        self.pre = [0]*self.b
        self.V = [0]*(2*self.b)
        self.block=[]
    def push(self,x):
        assert self.index < self.n
        x %= P
        if self.n<=2:
            self.x.append(x)
            ans=sum(v*self.h[self.index-i] for i,v in enumerate(self.x))%P
        else:
            r=self.index%self.b
            ans=(self.local.push(x)+self.pre[r])%P
            self.block.append(x)
            if r==self.b-1:
                X=transform_block(self.block)
                W=[(v+x*h)%P for v,x,h in zip(self.V,X,self.H[0])]
                Vnext=[ch.push(z) for ch,z in zip(self.children,X)]
                w=dft(W,inverse=True)
                v=dft(Vnext,inverse=True)
                self.pre=[(v[i]+w[i+self.b])%P for i in range(self.b)]
                self.V=Vnext
                self.block=[]
                self.local=Online(self.h[:self.b])
        self.index+=1
        return ans

def delayed(x,h,d):
    n=len(x)
    N=1<<(n-1).bit_length()
    b=1<<((d+1).bit_length()-1)
    q=N//b
    xp=x+[0]*(N-n)
    hp=h+[0]*(N-n)
    H=[transform_block(hp[i:i+b]) for i in range(0,N,b)]
    channels=[Online([H[j][f] for j in range(q)]) for f in range(2*b)]
    prev=[0]*(2*b)
    y=[]; times=[]
    for j in range(q):
        X=transform_block(xp[j*b:(j+1)*b])
        W=dft([ch.push(z) for ch,z in zip(channels,X)],inverse=True)
        y.extend((W[i]+prev[i+b])%P for i in range(b))
        times.extend([min(n-1,(j+1)*b-1)]*b)
        prev=W
    return y[:n],times[:n]

def run():
    rng=random.Random(20261202)
    counts={"chirp_entries":0,"rank_cases":0,"inverse_block_cases":0,"online_streams":0,"delay_streams":0,"deadline_checks":0,"inverse_roundtrips":0}
    for m in [1,2,4,8,16,32,64]:
        b=root(2*m)
        for r in range(m):
            for i in range(m):
                lhs=pow(b,(m+r-i)**2,P)
                rhs=pow(b,(m+r)**2,P)*pow(pow(b,-2,P),r*i,P)*pow(b,i*i,P)%P
                assert lhs==rhs
                counts["chirp_entries"]+=1
        # Use roots of order at least 2m, so m nodes a^{-2r} are distinct.
        for a in [b,root(256)]:
            h=[pow(a,j*j,P) for j in range(2*m)]
            g=inverse_kernel(h)
            A=[[h[m+r-i] for i in range(m)] for r in range(m)]
            C=[[g[m+r-i] for i in range(m)] for r in range(m)]
            G=toeplitz(g[:m])
            assert C==[[-v%P for v in row] for row in matmul(matmul(G,A),G)]
            counts["inverse_block_cases"]+=1
            for M in [A,C]:
                for r in sorted({0,1,m//2,m-1,m}):
                    assert rank(M[:r])==r
                    counts["rank_cases"]+=1
    for n in [1,2,4,8,16,32,64]:
        for _ in range(8):
            h=[rng.randrange(P) for _ in range(n)]
            x=[rng.randrange(P) for _ in range(n)]
            a=Online(h)
            assert [a.push(v) for v in x]==conv(x,h)
            counts["online_streams"]+=1
    for n in [1,2,3,4,5,7,8,11,16,17,31,32,47,64]:
        for _ in range(5):
            x=[rng.randrange(P) for _ in range(n)]
            h=[1]+[rng.randrange(P) for _ in range(n-1)]
            g=inverse_kernel(h)
            assert conv(conv(x,h),g)==x
            counts["inverse_roundtrips"]+=1
            for kernel in (h,g):
                for d in sorted({0,min(1,n-1),min(2,n-1),n//2,n-1}):
                    got,times=delayed(x,kernel,d)
                    assert got==conv(x,kernel)
                    assert all(t<=time<=min(t+d,n-1) for t,time in enumerate(times))
                    counts["delay_streams"]+=1
                    counts["deadline_checks"]+=n
    return {"status":"PASS","field":P,"seed":20261202,"checks":counts,
            "scope":"Exact modular identity and schedule checks, not a test of asymptotic claims or a fast DFT implementation."}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=run()
    text=json.dumps(result,indent=2)+'\n'
    print(text,end='')
    if args.output: args.output.write_text(text)
