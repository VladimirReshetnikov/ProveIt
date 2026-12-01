#!/usr/bin/env python3
"""Functional model of the rank/quantile reduction, not the fast thin-product engine.

Exact numbers (e.g. integers or Fraction) only. Indices are zero-based.
The oracle cache is lazy and a query uses an ordinary dot product; the paper
instead eagerly builds the cited selected-entry data structures. Small
bucket lengths and block sizes are chosen for testing, not asymptotics.
"""
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import ceil, log2
from random import Random
from typing import Optional


class BucketRank:
    """One block, pivot, subset and pair of factor weight matrices."""
    def __init__(self, A, B, U, V, S, pivot, bucket_size):
        n = len(A)
        self.n = n
        self.X = [[] for _ in range(n)]
        self.Y = [[] for _ in range(n)]  # Y transposed, for clarity
        self.correction = defaultdict(int)
        for k in sorted(S):
            # For ties in differences, row item precedes column item iff k<pivot.
            row_tag, col_tag = (0, 1) if k < pivot else (1, 0)
            entries = [(A[i][k] - A[i][pivot], row_tag, i, True) for i in range(n)]
            entries += [(B[pivot][j] - B[k][j], col_tag, j, False) for j in range(n)]
            entries.sort(key=lambda x: x[:3])
            groups = [entries[t:t+bucket_size] for t in range(0, 2*n, bucket_size)]
            for b, group in enumerate(groups):
                x = [0] * n
                y = [0] * n
                for _, _, i, isrow in group:
                    if isrow:
                        x[i] = U[i][k]
                for later in groups[b+1:]:
                    for _, _, j, isrow in later:
                        if not isrow:
                            y[j] = V[k][j]
                for i in range(n):
                    self.X[i].append(x[i])
                    self.Y[i].append(y[i])
                # Enumerate same-bucket pairs in sorted order.
                earlier_rows = []
                for _, _, index, isrow in group:
                    if isrow:
                        earlier_rows.append(index)
                    else:
                        j = index
                        for i in earlier_rows:
                            self.correction[i, j] += U[i][k] * V[k][j]

    def query(self, i, j):
        return sum(x*y for x, y in zip(self.X[i], self.Y[j])) + self.correction.get((i,j), 0)


class QuantileIndex:
    def __init__(self, A, B, U=None, V=None, block_size=4, bucket_size=3,
                 seed=1, repetitions=16, samples=None):
        n = len(A)
        assert n >= 1 and block_size >= 1 and bucket_size >= 1
        assert all(len(r) == n for r in A) and len(B) == n and all(len(r) == n for r in B)
        self.A, self.B, self.n = A, B, n
        self.ones = [[1]*n for _ in range(n)]
        self.U = self.ones if U is None else U
        self.V = self.ones if V is None else V
        assert all(len(M) == n and all(len(r) == n and all(isinstance(w,int) and w>=0 for w in r) for r in M) for M in (self.U,self.V))
        self.blocks = [tuple(range(t, min(t+block_size,n))) for t in range(0,n,block_size)]
        self.bucket_size = bucket_size
        self.block_size = block_size
        self.bits = max(1, (n-1).bit_length())
        rng = Random(seed)
        self.samples = []
        for H in self.blocks:
            if samples is not None:
                self.samples.append([frozenset(S) & frozenset(H) for S in samples])
                continue
            family = [frozenset(H)]
            for t in range(1, (len(H)-1).bit_length()+1):
                for _ in range(repetitions):
                    family.append(frozenset(k for k in H if rng.getrandbits(t) == 0))
            self.samples.append(list(dict.fromkeys(family)))
        self.cache = {}
        self.fallbacks = 0
        self.rank_queries = 0

    def key(self, i, j, k):
        return self.A[i][k]+self.B[k][j], k

    def weight(self, i, j, k):
        return self.U[i][k]*self.V[k][j]

    def rank(self, h, i, j, p, S=None, weighted=False):
        """Strict lexicographic rank within S (weighted or unit)."""
        H = self.blocks[h]
        S = frozenset(H) if S is None else frozenset(S)
        assert p in H and S.issubset(H)
        cache_key = (h,p,S,weighted)
        if cache_key not in self.cache:
            U,V = (self.U,self.V) if weighted else (self.ones,self.ones)
            self.cache[cache_key] = BucketRank(self.A,self.B,U,V,S,p,self.bucket_size)
        self.rank_queries += 1
        return self.cache[cache_key].query(i,j)

    def interval_count(self,h,i,j,lower,upper,S):
        """Count S intersected with the OPEN interval (lower,upper)."""
        S = frozenset(S)
        upper_rank = len(S) if upper is None else self.rank(h,i,j,upper,S)
        lower_rank = 0 if lower is None else self.rank(h,i,j,lower,S) + int(lower in S)
        return upper_rank-lower_rank

    def local_select(self,h,i,j,r):
        """One-based local order statistic, return global inner index."""
        H = self.blocks[h]
        assert 1 <= r <= len(H)
        lower = upper = None
        l,u = 0,len(H)+1  # one-based sentinel ranks
        while True:
            m = u-l-1
            assert l < r < u
            found = None
            for S in self.samples[h]:
                if self.interval_count(h,i,j,lower,upper,S) != 1:
                    continue
                k = 0
                for b in range(self.bits):
                    if self.interval_count(h,i,j,lower,upper,(a for a in S if (a>>b)&1)):
                        k |= 1<<b
                assert k in S
                assert lower is None or self.key(i,j,lower)<self.key(i,j,k)
                assert upper is None or self.key(i,j,k)<self.key(i,j,upper)
                p = 1+self.rank(h,i,j,k)
                assert l<p<u
                if 4*max(p-l-1,u-p-1) <= 3*m:
                    found=(k,p)
                    break
            if found is None:
                # Correct even with adversarial or empty samples.
                self.fallbacks += 1
                return sorted(H,key=lambda k:self.key(i,j,k))[r-1]
            k,p=found
            if p==r:
                return k
            if r<p:
                upper,u=k,p
            else:
                lower,l=k,p

    def cutoff(self,h,i,j,t):
        """Number of block keys STRICTLY less than t=(value,tie_index)."""
        l,u=0,len(self.blocks[h])
        while l<u:
            mid=(l+u+1)//2
            k=self.local_select(h,i,j,mid)
            if self.key(i,j,k)<t:
                l=mid
            else:
                u=mid-1
        return l

    def prefix(self,h,i,j,r):
        """Total multiplicity of the first r block keys."""
        if r==0:
            return 0
        k=self.local_select(h,i,j,r)
        return self.rank(h,i,j,k,weighted=True)+self.weight(i,j,k)

    def less(self,i,j,t):
        return sum(self.prefix(h,i,j,self.cutoff(h,i,j,(t,-1))) for h in range(len(self.blocks)))

    def le(self,i,j,t):
        return sum(self.prefix(h,i,j,self.cutoff(h,i,j,(t,self.n))) for h in range(len(self.blocks)))

    def range_count(self,i,j,lo,hi):
        return 0 if lo>hi else self.le(i,j,hi)-self.less(i,j,lo)

    def total(self,i,j):
        return sum(self.prefix(h,i,j,len(H)) for h,H in enumerate(self.blocks))

    def quantile(self,i,j,r):
        """One-based weighted order statistic, exact lexicographic witness."""
        if not 1 <= r <= self.total(i,j):
            raise ValueError('rank outside positive total weight')
        lo=[1]*len(self.blocks)
        hi=[len(H) for H in self.blocks]
        while True:
            mids=[]
            for h,H in enumerate(self.blocks):
                if lo[h]<=hi[h]:
                    mid=(lo[h]+hi[h])//2
                    k=self.local_select(h,i,j,mid)
                    mids.append((self.key(i,j,k),hi[h]-lo[h]+1,k))
            assert mids
            size=sum(w for _,w,_ in mids)
            acc=0
            for key,w,k in sorted(mids):
                acc+=w
                if 2*acc>=size:
                    pivot=key
                    pivot_k=k
                    break
            cuts=[self.cutoff(h,i,j,pivot) for h in range(len(self.blocks))]
            below=sum(self.prefix(h,i,j,p) for h,p in enumerate(cuts))
            through=below+self.weight(i,j,pivot_k)
            if below<r<=through:
                return pivot_k
            if r<=below:
                hi=[min(hi[h],cuts[h]) for h in range(len(self.blocks))]
            else:
                lo=[max(lo[h],cuts[h]+1+int(pivot_k in H)) for h,H in enumerate(self.blocks)]
            new_size=sum(max(0,hi[h]-lo[h]+1) for h in range(len(self.blocks)))
            assert 4*new_size<=3*size, (size,new_size)

    def sample_range(self,i,j,lo,hi,rng):
        if lo>hi:
            raise ValueError('empty interval')
        a,b=self.less(i,j,lo),self.le(i,j,hi)
        if a==b:
            raise ValueError('zero mass')
        return self.quantile(i,j,rng.randrange(a+1,b+1))


def test():
    rng=Random(20261201)
    count={'rank':0,'selection':0,'range':0,'quantile':0,'sampling':0,'fallback':0}
    # Tie-heavy, rational, signed values, zero and non-unit multiplicities.
    for n in range(1,8):
        for trial in range(4):
            A=[[Fraction(rng.randrange(-3,4),rng.choice((1,2,3))) for _ in range(n)] for _ in range(n)]
            B=[[Fraction(rng.randrange(-3,4),rng.choice((1,2,3))) for _ in range(n)] for _ in range(n)]
            U=[[rng.randrange(4) for _ in range(n)] for _ in range(n)]
            V=[[rng.randrange(4) for _ in range(n)] for _ in range(n)]
            if trial==0: A=[[0]*n for _ in range(n)]; B=[[0]*n for _ in range(n)]
            if trial==1: U=[[0]*n for _ in range(n)]
            idx=QuantileIndex(A,B,U,V,block_size=min(n,3+trial%2),bucket_size=1+trial,seed=trial,repetitions=16)
            for i,j in product(range(n),repeat=2):
                all_keys=sorted(range(n),key=lambda k:idx.key(i,j,k))
                for h,H in enumerate(idx.blocks):
                    ordered=[k for k in all_keys if k in H]
                    for r,k in enumerate(ordered,1):
                        assert idx.local_select(h,i,j,r)==k;count['selection']+=1
                    for p in H:
                        for S in (frozenset(H),frozenset(k for k in H if k%2==0),frozenset()):
                            for weighted in (False,True):
                                expected=sum(idx.weight(i,j,k) if weighted else 1 for k in S if idx.key(i,j,k)<idx.key(i,j,p))
                                assert idx.rank(h,i,j,p,S,weighted)==expected;count['rank']+=1
                for lo,hi in ((-5,5),(-1,1),(0,0),(2,-2),(Fraction(-1,2),Fraction(1,3))):
                    expected=sum(idx.weight(i,j,k) for k in range(n) if lo<=idx.key(i,j,k)[0]<=hi)
                    assert idx.range_count(i,j,lo,hi)==expected; count['range']+=1
                expanded=[k for k in all_keys for _ in range(idx.weight(i,j,k))]
                assert idx.total(i,j)==len(expanded)
                if expanded:
                    for r in sorted({1,len(expanded),(len(expanded)+1)//2,rng.randint(1,len(expanded))}):
                        assert idx.quantile(i,j,r)==expanded[r-1];count['quantile']+=1
                    assert idx.sample_range(i,j,-100,100,rng) in expanded;count['sampling']+=1
                else:
                    try:idx.quantile(i,j,1)
                    except ValueError:pass
                    else:raise AssertionError('zero mass accepted')
            count['fallback']+=idx.fallbacks
    # Deliberately adversarial sample family: exercise exact fallback.
    n=6;A=[[i*k-k*k for k in range(n)] for i in range(n)];B=[[j*k+k*k for j in range(n)] for k in range(n)]
    idx=QuantileIndex(A,B,block_size=3,bucket_size=2,samples=[])
    for i,j in product(range(n),repeat=2):
        for r in range(1,n+1):
            assert idx.quantile(i,j,r)==sorted(range(n),key=lambda k:idx.key(i,j,k))[r-1]
            count['quantile']+=1
    assert idx.fallbacks>0
    count['fallback']+=idx.fallbacks
    print('PASS',count)
    print('Scope: functional reduction only; naive products and lazy cache, not performance validation.')

if __name__=='__main__':test()
