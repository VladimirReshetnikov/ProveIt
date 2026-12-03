from branchrank import *
from fractions import Fraction as Q
from functools import lru_cache
import random

P=1000000007


def check_completion():
    rng=Random(192)
    checks=0
    for h in range(1,6):
        for _ in range(30):
            B=[[rng.randrange(9) for _ in range(h)] for _ in range(h)]
            # Generate exact rank profiles, including zero and repeated rows.
            for i in range(rng.randrange(h+1),h):
                B[i]=[0]*h
            X=[[rng.randrange(P) for _ in range(h)] for _ in range(h)]
            Y=[[rng.randrange(P) for _ in range(h)] for _ in range(h)]
            for k in range(h+1):
                XY=[[sum(X[i][t]*Y[t][j] for t in range(k))%P for j in range(h)] for i in range(h)]
                S=[[(B[i][j]+XY[i][j])%P for j in range(h)] for i in range(h)]
                mi,md=inverse_det(completion(B,X,Y,k,P),P)
                si,sd=inverse_det(S,P)
                assert md==sd
                assert bool(md)==(rank(B,P)>=h-k)
                if mi is not None:
                    assert tuple(tuple(row[:h]) for row in mi[:h])==si
                checks+=1
    print('Schur, determinant, inverse block and ladder genericity:',checks,'checks')


def check_ladder():
    rng=Random(18)
    h=5
    A=[[0]*h for _ in range(h)]
    ds=RankLadder(A,P,rng)
    states=[(ds.initial,A)]
    for t in range(180):
        # Fork root or a repeatedly used late version, or continue the spine.
        par=0 if t%7==0 else min(13,len(states)-1) if t%5==0 else rng.randrange(len(states)) if t%3==0 else len(states)-1
        s,a=states[par]
        i,j=(t%h,t%h) if t%3==0 else (rng.randrange(h),rng.randrange(h))
        delta=-a[i][j] if t%4==0 else rng.randrange(-5,6)
        b=[row[:] for row in a]
        b[i][j]=(b[i][j]+delta)%P
        s2=ds.step(s,i,j,delta)
        states.append((s2,b))
        for q in (par,len(states)-1,rng.randrange(len(states))):
            sq,aq=states[q]
            assert ds.estimate(sq)==rank(aq,P)
            inv,det=inverse_det(aq,P)
            assert ds.determinant(sq)==det
            if inv is not None:
                assert ds.inverse_entry(sq,i,j)==inv[i][j]
    assert ds.backend.edits<=4*180
    assert ds.backend.probes<=4*180
    print('Uncompressed ladder:',len(states)-1,'branching edits;',ds.backend.edits,'accepted hidden edits;',ds.backend.probes,'probes')


def check_rank():
    rng=Random(923)
    m,n,R=7,8,2
    h,d,L=parameters(R,200,0.1)
    # Large prime satisfies theorem's sample size for this workload.
    assert P>=L
    initial=[(0,0,2),(2,3,3),(0,0,-1)]
    ds=BranchRank(m,n,R,P,initial,d=d,seed=31)
    A=[[0]*n for _ in range(m)]
    for i,j,x in initial:A[i][j]=(A[i][j]+x)%P
    history=[A]
    for t in range(150):
        par=0 if t%6==0 else min(15,len(history)-1) if t%9==0 else rng.randrange(len(history)) if t%2 else len(history)-1
        a=history[par]
        for _ in range(1000):
            i,j=rng.randrange(m),rng.randrange(n)
            delta=-a[i][j] if rng.randrange(3)==0 else rng.randrange(-9,10)
            b=[row[:] for row in a];b[i][j]=(b[i][j]+delta)%P
            if rank(b,P)<=R:break
        else:raise AssertionError('could not find legal edit')
        v=ds.add(par,i,j,delta)
        assert v==len(history)
        history.append(b)
        for q in (0,par,v,rng.randrange(len(history))):
            assert ds.rank(q)==rank(history[q],P)
            assert ds.fork(q)==q
    assert ds.ladder.backend.edits<=4*150*d*d
    print('Compressed rank:',len(history)-1,'legal edits;',len(ds.ladder.backend.versions),'hidden inverse versions; theorem d =',d)


def check_pairs():
    rng=Random(98)
    m,n,R=8,9,1
    # Exercise the proof's larger sketch and pair-query semantics.
    h,d,L=parameters(R,60,0.2,pairs=True)
    p=2305843009213693951  # 2^61-1 prime
    assert p>=L
    ds=BranchRank(m,n,R,p,d=d,seed=61,pairs=True)
    hist=[[[0]*n for _ in range(m)]]
    for t in range(40):
        par=0 if t%3==0 else rng.randrange(len(hist))
        a=hist[par]
        for _ in range(200):
            i,j=rng.randrange(m),rng.randrange(n)
            delta=-a[i][j] if t%4==0 else rng.randrange(1,10)
            b=[row[:] for row in a];b[i][j]=(b[i][j]+delta)%p
            if rank(b,p)<=R:break
        else:raise AssertionError('no legal edit')
        ds.add(par,i,j,delta);hist.append(b)
    checks=0
    for v,A in enumerate(hist):
        for w,B in enumerate(hist):
            expected=(rank([[x-y for x,y in zip(a,b)] for a,b in zip(A,B)],p),
                      rank([a+b for a,b in zip(A,B)],p),rank(A+B,p))
            assert ds.pair_stats(v,w)==expected
            checks+=1
    print('Pair ranks:',checks,'ordered historical pairs; distance, column join, row join')


def check_bad_randomness():
    # Both sketches collapse to zero; even then a numeric output is a lower bound.
    ds=BranchRank(3,3,2,P,seed=4)
    for k in range(3):
        ds.left.cache[k]=();ds.right.cache[k]=()
    v=ds.add(0,0,0,1)
    assert ds.rank(v)==0 and rank([[1,0,0],[0,0,0],[0,0,0]],P)==1
    # A singular update is tested before publication; no new inverse version.
    b=DenseInverse([[1]],P)
    assert b.try_add(0,0,0,-1) is None and len(b.versions)==1
    # Inadequate padding: full-rank root can initialize, but switch fails.
    ladder=RankLadder([[1]],P,Random(0),X=[[1]],Y=[[-1]])
    try:
        ladder.step(ladder.initial,0,0,-1)
    except LadderFailure:
        assert ladder.estimate(ladder.initial)==1
    else:raise AssertionError('expected clean failure')
    print('Forced sketch collision, rejected singular edit, failed padding: passed')


def maxmatch(n,edges):
    @lru_cache(None)
    def f(mask):
        if not mask:return 0
        i=(mask&-mask).bit_length()-1
        rem=mask^(1<<i)
        return max([f(rem)]+[1+f(rem^(1<<j)) for j in range(i+1,n) if (rem>>j)&1 and (i,j) in edges])
    return f((1<<n)-1)


def check_matching():
    n,K=5,1
    rng=Random(987)
    ds=BranchMatching(n,K,P,seed=56,d=8)
    hist=[frozenset()]
    for t in range(70):
        parent=0 if t%8==0 else rng.randrange(len(hist)) if t%2 else len(hist)-1
        for _ in range(50):
            e=tuple(sorted(rng.sample(range(n),2)))
            edges=set(hist[parent]);ins=e not in edges
            if ins:edges.add(e)
            else:edges.remove(e)
            if maxmatch(n,frozenset(edges))<=K:break
        else:raise AssertionError('no legal graph edit')
        v=ds.edit(parent,*e,ins)
        hist.append(frozenset(edges))
        for q in (v,parent,rng.randrange(len(hist))):
            assert ds.size(q)==maxmatch(n,hist[q])
    print('Matching adapter:',len(hist)-1,'branching edge edits, brute-force comparison')


def check_exponents():
    a,b=Q(12581,25000),Q(20167,25000)
    def rho(x,y,z):
        x,y,z=sorted((x,y,z),reverse=True)
        return x+y+max(0,(x+y)*z-x*y)**2/(4*x*y*z)
    terms=(a+b,rho(Q(1),a,b)-a,rho(Q(1),Q(1),b)-b)
    assert max(terms)==Q(8187,6250)<Q(131,100)<Q(281,200)
    print('Exact BNS term bounds:',', '.join(f'{float(x):.12f}' for x in terms))
    print('BranchWood retained-space exponent:',float(Q(37,31)))


if __name__=='__main__':
    check_completion();check_ladder();check_rank();check_pairs();check_bad_randomness();check_matching();check_exponents()
    print('ALL CHECKS PASSED. Classical dense backend; no fast-kernel benchmark.')
