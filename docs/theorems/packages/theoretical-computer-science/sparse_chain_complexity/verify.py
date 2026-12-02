"""Finite exact checks of the reductions; not an implementation of fast upstream algorithms.

The nested recovery reference uses dense Vandermonde sketches and exhaustive
support search, purely to test the invariant on small rational examples.
"""
from fractions import Fraction as F
from itertools import combinations
import random


def zeros(r,c): return [[F(0) for _ in range(c)] for _ in range(r)]
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def transpose(a): return [list(v) for v in zip(*a)]
def mm(a,b):
    assert len(a[0])==len(b)
    bt=transpose(b)
    return [[sum((x*y for x,y in zip(row,col)),F(0)) for col in bt] for row in a]
def add(a,b,sign=1): return [[x+sign*y for x,y in zip(u,v)] for u,v in zip(a,b)]
def chain(a):
    p=a[0]
    for b in a[1:]: p=mm(p,b)
    return p

def fan(a):
    dims=[len(a[0])]+[len(b[0]) for b in a]
    j=min(range(len(dims)),key=lambda i:dims[i]);k=len(a)
    if j==0: return chain(a)
    if j==k:
        p=a[-1]
        for b in reversed(a[:-1]): p=mm(b,p)
        return p
    left=a[j-1]
    for b in reversed(a[:j-1]): left=mm(b,left)
    return mm(left,chain(a[j:]))

def trace(a): return sum((a[i][i] for i in range(len(a))),F(0))
def nnz(a): return sum(x!=0 for row in a for x in row)
def randmat(r,c,rng): return [[F(rng.randint(-3,3)) for _ in range(c)] for _ in range(r)]


def pad(a,r,c):
    b=zeros(r,c)
    for i,row in enumerate(a):
        for j,x in enumerate(row): b[i][j]=x
    return b


def cyclic_tests(rng):
    count=0
    for _ in range(100):
        k=rng.randint(2,7);d=[rng.randint(1,5) for _ in range(k+1)]
        a=[randmat(d[i],d[i+1],rng) for i in range(k)]
        assert chain(a)==fan(a)
        count+=1
        # Preserve an arbitrary edge, and collapse its complementary path.
        m=min(d);l=k+1
        for i in range(l):
            edges=[None]*l
            u,v=d[i],d[(i+1)%l]
            X=randmat(u,v,rng);Y=randmat(v,m,rng);Z=randmat(m,u,rng)
            edges[i]=X
            edges[(i+1)%l]=pad(Y,v,d[(i+2)%l])
            edges[(i-1)%l]=pad(Z,d[(i-1)%l],u)
            for j in range(l):
                if edges[j] is None:
                    edges[j]=pad(eye(m),d[j],d[(j+1)%l])
            assert trace(chain(edges))==trace(chain([X,Y,Z]))
            count+=1
        # Pad only the output ends; no intermediate-size change.
        r=rng.randint(1,d[0]);c=rng.randint(1,d[-1])
        smaller=[row[:] for row in a[0][:r]]
        last=[row[:c] for row in a[-1]]
        small=[smaller,*a[1:-1],last]
        large=[pad(smaller,d[0],d[1]),*a[1:-1],pad(last,d[-2],d[-1])]
        assert chain(large)==pad(chain(small),d[0],d[-1])
        count+=1
    return count


def sketch(n,k):
    if 2*k>=n: return eye(n)
    return [[F((j+1)**i) for j in range(n)] for i in range(2*k)]


def solve_unique(A,b):
    """Solve a full-column-rank rectangular system, or return None."""
    if not A[0]: return [] if not any(b) else None
    mat=[list(map(F,row))+[F(v)] for row,v in zip(A,b)]
    r,c=len(A),len(A[0]);p=0
    for j in range(c):
        i=next((i for i in range(p,r) if mat[i][j]),None)
        if i is None: return None
        mat[i],mat[p]=mat[p],mat[i]
        v=mat[p][j];mat[p]=[x/v for x in mat[p]]
        for i in range(r):
            if i!=p and mat[i][j]:
                v=mat[i][j];mat[i]=[x-v*y for x,y in zip(mat[i],mat[p])]
        p+=1
    if any(row[-1] for row in mat[p:]): return None
    return [mat[j][-1] for j in range(c)]


def safe_decode(H,y,k):
    """Exact on k-sparse inputs, otherwise bounded support (or zero)."""
    n=len(H[0]);k=min(k,n)
    if not any(y): return [F(0)]*n
    if H==eye(n): return y[:] if sum(x!=0 for x in y)<=k else [F(0)]*n
    for j in range(1,k+1):
        for ids in combinations(range(n),j):
            ans=solve_unique([[row[i] for i in ids] for row in H],y)
            if ans is not None:
                out=[F(0)]*n
                for i,v in zip(ids,ans): out[i]=v
                return out
    return [F(0)]*n


def nested(r,c,K,oracle,truth):
    """Graia's nested correction, with slow field-specific reference sketches."""
    assert nnz(truth)<=K
    if K==0: return zeros(r,c),0,0
    K=min(K,r*c)
    D=zeros(r,c);Q=0;t=1;rounds=0;wrong_updates=0
    while True:
        q=min(r,t+Q)
        p=min(c,K if t==1 else (K+t//2-1)//(t//2))
        H,G=sketch(r,q),sketch(c,p)
        sketch_value=oracle(H,G)
        assert sketch_value==mm(mm(H,truth),transpose(G))
        W=add(sketch_value,mm(mm(H,D),transpose(G)),-1)
        # Outer recovery over a direct product: decode each coordinate.
        X=[safe_decode(G,row,p) for row in W]
        E=add(truth,D,-1)
        assert X==mm(H,E)
        for j,vec in enumerate(transpose(X)):
            if not any(vec): continue
            delta=safe_decode(H,vec,q)
            assert sum(x!=0 for x in delta)<=q
            if delta!=[row[j] for row in E] and any(delta): wrong_updates+=1
            for i,v in enumerate(delta): D[i][j]+=v
        Q+=q;rounds+=1
        for actual,guess in zip(transpose(truth),transpose(D)):
            if sum(x!=0 for x in actual)<=t: assert guess==actual
            assert sum(x!=0 for x in guess)<=Q
        if t>=min(r,K): break
        t*=2
    assert D==truth
    return D,rounds,wrong_updates


def sketch_of_chain(A,H,G):
    return chain([mm(H,A[0]),*A[1:-1],mm(A[-1],transpose(G))])


def inv(A):
    n=len(A);cols=[]
    for j in range(n):
        x=solve_unique(A,[F(i==j) for i in range(n)])
        assert x is not None
        cols.append(x)
    return transpose(cols)


def invertible(n,rng):
    A=eye(n)
    for _ in range(3*n):
        i,j=rng.sample(range(n),2);v=rng.choice([-2,-1,1,2])
        A[i]=[x+v*y for x,y in zip(A[i],A[j])]
    return A


def recovery_tests(rng):
    cases=rounds=wrong=0
    for _ in range(60):
        n=rng.randint(2,6);k=rng.randint(2,5)
        factors=[invertible(n,rng) for _ in range(k-1)]
        P=zeros(n,n)
        for i,j in rng.sample(list((i,j) for i in range(n) for j in range(n)),rng.randint(0,n*n)):
            P[i][j]=F(rng.choice([-3,-2,-1,1,2,3]))
        # Last factor enforces the sparse numerical product via exact cancellation.
        factors.append(mm(inv(chain(factors)),P))
        assert chain(factors)==P
        out,r,w=nested(n,n,nnz(P),lambda H,G:sketch_of_chain(factors,H,G),P)
        assert out==P;cases+=1;rounds+=r;wrong+=w
        # Sum of chains: summands can have full support, but their sum is P.
        A=[invertible(n,rng),invertible(n,rng)]
        B=[invertible(n,rng)]
        B.append(mm(inv(B[0]),add(P,chain(A),-1)))
        assert add(chain(A),chain(B))==P
        out,r,w=nested(n,n,nnz(P),lambda H,G:add(sketch_of_chain(A,H,G),sketch_of_chain(B,H,G)),P)
        assert out==P;cases+=1;rounds+=r;wrong+=w
    # Explicit adversarial false tentative update: [1,-2,1,0,0] is
    # annihilated by the first two power-sum rows; e_4 survives.
    P=zeros(5,3)
    for i,v in enumerate([1,-2,1,1,0]):P[i][0]=F(v)
    out,r,w=nested(5,3,4,lambda H,G:mm(mm(H,P),transpose(G)),P)
    assert out==P and w>=1
    return cases+1,rounds+r,wrong+w

if __name__=='__main__':
    rng=random.Random(20261202)
    a=cyclic_tests(rng)
    c,r,w=recovery_tests(rng)
    print('Exact chain fan, cyclic triangle specialization, and zero-padding checks:',a)
    print('Exact nested recovery cases (products, sums, adversarial update):',c)
    print('Nonempty recovery rounds:',r)
    print('Incorrect nonzero tentative updates later corrected:',w)
    print('All finite rational matrix checks passed.')
