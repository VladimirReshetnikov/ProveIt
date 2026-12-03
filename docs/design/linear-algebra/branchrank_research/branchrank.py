"""BranchRank: exact finite-field semantic reference (not fast kernels).

The persistent dense inverse backend implements the same interface as the
asymptotic inverse backends in the paper. All coordinates are zero-based.
The caller supplies a prime modulus; the prototype uses Python's seeded PRNG
for reproducibility, not a cryptographic or truly random sampler.
"""
from dataclasses import dataclass
from random import Random
from math import ceil, log2


class LadderFailure(RuntimeError):
    """An unlucky regularizer; no new public version has been published."""


def rank(A, p):
    a = [list(map(lambda x: x % p, row)) for row in A]
    if not a:
        return 0
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        z = pow(a[r][j], -1, p)
        a[r] = [(x*z) % p for x in a[r]]
        for i in range(r+1, len(a)):
            if a[i][j]:
                z = a[i][j]
                a[i] = [(x-z*y) % p for x,y in zip(a[i],a[r])]
        r += 1
        if r == len(a):
            break
    return r


def inverse_det(A, p):
    n = len(A)
    a = [[x % p for x in row] + [int(i==j) for j in range(n)]
         for i,row in enumerate(A)]
    det = 1
    for j in range(n):
        k = next((i for i in range(j,n) if a[i][j]), None)
        if k is None:
            return None, 0
        if k != j:
            a[j],a[k] = a[k],a[j]
            det = -det
        v = a[j][j]
        det = det*v % p
        iv = pow(v,-1,p)
        a[j] = [x*iv % p for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                z = a[i][j]
                a[i] = [(x-z*y) % p for x,y in zip(a[i],a[j])]
    return tuple(tuple(row[n:]) for row in a), det % p


def multiply(A,B,p):
    return [[sum(x*y for x,y in zip(row,col)) % p for col in zip(*B)]
            for row in A]


class DenseInverse:
    """Persistent explicit inverse; O(h^2) work/words per successful edit."""
    def __init__(self,A,p):
        self.p=p
        inv,det=inverse_det(A,p)
        if inv is None:
            raise LadderFailure('singular initial completion')
        self.versions=[(inv,det)]
        self.probes=0
        self.edits=0

    def entry(self,v,i,j):
        return self.versions[v][0][i][j]

    def det(self,v):
        return self.versions[v][1]

    def try_add(self,v,i,j,delta):
        """Pre-test singularity, then update from a retained parent."""
        inv,det=self.versions[v]
        p=self.p
        delta %= p
        self.probes+=1
        s=(1+delta*inv[j][i]) % p
        if not s:
            return None
        if not delta:
            return v
        z=delta*pow(s,-1,p) % p
        row=inv[j]
        out=tuple(tuple((x-z*inv[r][i]*y) % p for x,y in zip(line,row))
                  for r,line in enumerate(inv))
        self.versions.append((out,det*s % p))
        self.edits+=1
        return len(self.versions)-1


def completion(B,X,Y,k,p):
    """M(B,k) = [B X 0; 0 I D_k; Y 0 I]."""
    h=len(B)
    M=[[0]*(3*h) for _ in range(3*h)]
    for i in range(h):
        M[i][:h]=[x%p for x in B[i]]
        M[i][h:2*h]=[x%p for x in X[i]]
        M[2*h+i][:h]=[x%p for x in Y[i]]
        M[h+i][h+i]=1
        M[2*h+i][2*h+i]=1
        M[h+i][2*h+i]=int(i<k)
    return M


@dataclass(frozen=True)
class LadderState:
    root: int
    k: int


class RankLadder:
    """All stored states are nonsingular. Only h-k, a lower bound, is exposed."""
    def __init__(self,B,p,rng,backend=DenseInverse,X=None,Y=None):
        self.h=len(B)
        self.p=p
        h=self.h
        self.X=X if X is not None else [[rng.randrange(p) for _ in range(h)] for _ in range(h)]
        self.Y=Y if Y is not None else [[rng.randrange(p) for _ in range(h)] for _ in range(h)]
        k=h-rank(B,p)
        self.backend=backend(completion(B,self.X,self.Y,k,p),p)
        self.initial=LadderState(0,k)

    def _toggle(self,v,k,activate):
        # toggle zero-based switch k
        return self.backend.try_add(v,self.h+k,2*self.h+k,1 if activate else -1)

    def step(self,state,i,j,delta):
        h=self.h
        v,k=state.root,state.k
        if not delta % self.p:
            return state
        if k<h:
            w=self._toggle(v,k,True)
            if w is None:
                raise LadderFailure('extra padding switch failed')
            v,k=w,k+1
        w=self.backend.try_add(v,i,j,delta)
        if w is None:
            raise LadderFailure('buffered matrix edit failed')
        v=w
        for _ in range(2):
            if not k:
                break
            w=self._toggle(v,k-1,False)
            if w is None:
                break
            v,k=w,k-1
        return LadderState(v,k)

    def estimate(self,state):
        return self.h-state.k

    def determinant(self,state):
        return 0 if state.k else self.backend.det(state.root)

    def inverse_entry(self,state,i,j):
        if state.k:
            raise ValueError('reported singular (or sketch error)')
        return self.backend.entry(state.root,i,j)


class SparseSketch:
    """Lazy independently sampled column vectors; sums repeated bucket draws."""
    def __init__(self,h,d,p,rng):
        self.h,self.d,self.p,self.rng=h,d,p,rng
        self.cache={}

    def vector(self,i):
        if i not in self.cache:
            a={}
            for _ in range(self.d):
                k=self.rng.randrange(self.h)
                a[k]=(a.get(k,0)+self.rng.randrange(self.p)) % self.p
            self.cache[i]=tuple(sorted((k,x) for k,x in a.items() if x))
        return self.cache[i]


def parameters(R,T,eta,pairs=False):
    """Sufficient theorem parameters (eta in (0,1); exact for practical sizes)."""
    assert R>=1 and T>=0 and 0<eta<1
    h=(4 if pairs else 2)*R
    Q=4*(T+1)**2 if pairs else T+1
    d=ceil(log2(32*h*h*Q/eta))
    L=ceil(16*h*(h+1)*(1+T*d*d+Q)/eta)
    return h,d,L


class BranchRank:
    """Versioned sparse additive rank oracle. No ambient dense A is retained.

    initial is an iterable of (row, column, value), with duplicates additive.
    cap is a promise on public versions, not checked by this reference.
    """
    def __init__(self,m,n,cap,p,initial=(),*,d=8,seed=0,backend=DenseInverse,pairs=False):
        if not (1<=cap<=min(m,n)):
            raise ValueError('invalid positive rank cap')
        self.m,self.n,self.h,self.p=m,n,(4 if pairs else 2)*cap,p
        self.pairs=pairs
        rng=Random(seed)
        # Independent random streams in the mathematical model; seeded here.
        self.left=SparseSketch(self.h,d,p,Random(rng.getrandbits(128)))
        self.right=SparseSketch(self.h,d,p,Random(rng.getrandbits(128)))
        B=[[0]*self.h for _ in range(self.h)]
        for i,j,delta in initial:
            self._check(i,j)
            for a,b,x in self._edits(i,j,delta):
                B[a][b]=(B[a][b]+x)%p
        self.ladder=RankLadder(B,p,Random(rng.getrandbits(128)),backend)
        self.versions=[self.ladder.initial]
        # The reference copies the small sketch; the paper path-copies cells.
        self.sketches=[tuple(map(tuple,B))] if pairs else None

    def _check(self,i,j):
        if not (0<=i<self.m and 0<=j<self.n):
            raise IndexError((i,j))

    def _edits(self,i,j,delta):
        p=self.p
        if delta%p:
            for a,x in self.left.vector(i):
                for b,y in self.right.vector(j):
                    z=delta*x*y%p
                    if z:
                        yield a,b,z

    def add(self,v,i,j,delta):
        self._check(i,j)
        state=self.versions[v]
        B=[list(row) for row in self.sketches[v]] if self.pairs else None
        for a,b,x in self._edits(i,j,delta):
            state=self.ladder.step(state,a,b,x)
            if B is not None:
                B[a][b]=(B[a][b]+x)%self.p
        self.versions.append(state)
        if B is not None:
            self.sketches.append(tuple(map(tuple,B)))
        return len(self.versions)-1

    def rank(self,v):
        return self.ladder.estimate(self.versions[v])

    def pair_stats(self,v,w):
        """Return (rank difference, joint column rank, joint row rank)."""
        if not self.pairs:
            raise ValueError("pair mode was not enabled")
        A,B=self.sketches[v],self.sketches[w]
        diff=[[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
        return (rank(diff,self.p),rank([a+b for a,b in zip(A,B)],self.p),rank(A+B,self.p))

    def fork(self,v):
        self.versions[v] # validate
        return v


class BranchMatching:
    """Size-only matching adapter for legal edge insertions/deletions.

    The graph's edge set is a caller responsibility in this prototype.
    """
    def __init__(self,n,cap,p,edges=(),*,d=8,seed=0):
        self.n,self.p=n,p
        self.rng=Random(seed+10**6)
        self.labels={}
        records=[]
        for u,v in edges:
            u,v=self._edge(u,v)
            x=self._label(u,v)
            records.extend(((u,v,x),(v,u,-x)))
        self.rank_index=BranchRank(n,n,min(n,2*cap),p,records,d=d,seed=seed)
        self.public=[0]

    def _edge(self,u,v):
        if not (0<=u<self.n and 0<=v<self.n and u!=v):
            raise ValueError('invalid edge')
        return tuple(sorted((u,v)))

    def _label(self,u,v):
        if (u,v) not in self.labels:
            self.labels[u,v]=self.rng.randrange(self.p)
        return self.labels[u,v]

    def edit(self,v,u,w,insert):
        u,w=self._edge(u,w)
        x=self._label(u,w)*(1 if insert else -1)
        a=self.rank_index.add(self.public[v],u,w,x)
        b=self.rank_index.add(a,w,u,-x)
        self.public.append(b)
        return len(self.public)-1

    def size(self,v):
        return self.rank_index.rank(self.public[v])//2
