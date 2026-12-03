"""Differential tests with independent cost-polynomial DP and Leibniz determinant.
Run: python verify.py
"""
import itertools
import random
from spectraljet import SpectralJet


def cadd(a,b,p):
    return tuple((x+y)%p for x,y in zip(a,b))


def cmul(a,b,p,C):
    return tuple(sum(a[i]*b[k-i] for i in range(k+1))%p for k in range(C+1))


def series_mul(a,b,p,K,C):
    """Independent convolution: first z-degree then cost-degree."""
    w=C+1
    aa=[a[i*w:(i+1)*w] for i in range(K+1)]
    bb=[b[i*w:(i+1)*w] for i in range(K+1)]
    out=[]
    for k in range(K+1):
        v=[0]*w
        for i in range(k+1):
            t=cmul(aa[i],bb[k-i],p,C)
            for j in range(w):
                v[j]=(v[j]+t[j])%p
        out.extend(v)
    return tuple(out)


def oracle(A,p,K,C):
    n=len(A); w=C+1; N=(K+1)*w
    zero=(0,)*w; one=(1,)+(0,)*C
    curr=[[one if i==j else zero for j in range(n)] for i in range(n)]
    series=[[list(curr[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(K):
        nxt=[[zero for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                v=zero
                for h in range(n):
                    v=cadd(v,cmul(curr[i][h],A[h][j],p,C),p)
                nxt[i][j]=v
                series[i][j].extend(v)
        curr=nxt
    trace=tuple(sum(series[i][i][k] for i in range(n))%p for k in range(N))
    # Direct permutation expansion, with no determinant lemma or inverse.
    M=[[tuple(list(one if i==j else zero)+[-a%p for a in A[i][j]]+[0]*((K-1)*w))
        for j in range(n)] for i in range(n)]
    det=[0]*N
    for perm in itertools.permutations(range(n)):
        inv=sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        prod=(1,)+(0,)*(N-1)
        for i,j in enumerate(perm):
            prod=series_mul(prod,M[i][j],p,K,C)
        for k in range(N):
            det[k]=(det[k]+(-1 if inv%2 else 1)*prod[k])%p
    return series,tuple(det),trace


def update(A,i,j,delta,p,assign=False):
    B=[list(row) for row in A]
    B[i][j]=tuple(x%p for x in delta) if assign else cadd(A[i][j],delta,p)
    return B


def run_case(p,K,C,b,B,seed):
    rng=random.Random(seed); n=3 if p==2 else 4
    A=[[tuple(rng.randrange(p) if rng.random()<.5 else 0 for _ in range(C+1))
        for _ in range(n)] for _ in range(n)]
    sj=SpectralJet(A,p,K,C,b,B)
    snapshots=[A]; truth=[]; q=0; hypot=0
    def check(v,all_pairs=False):
        nonlocal q
        if v==len(truth):
            truth.append(oracle(snapshots[v],p,K,C))
        series,det,tr=truth[v]
        assert sj.v[v].det==det,(v,'det')
        assert sj.v[v].traces==tr,(v,'trace')
        assert series_mul(det,sj.v[v].zeta,p,K,C)==sj.r.one
        assert sj.zeta_coefficient(v,0,0)==1
        pairs=list(itertools.product(range(n),repeat=2)) if all_pairs else [(rng.randrange(n),rng.randrange(n))]
        for i,j in pairs:
            assert sj.entry(v,i,j)==tuple(series[i][j]),(v,i,j,'walk')
            q+=1
        for _ in range(2):
            k,c=rng.randrange(K+1),rng.randrange(C+1)
            assert sj.closed(v,k,c)==tr[k*(C+1)+c]
            assert sj.characteristic(v,k,c)==det[k*(C+1)+c]
    check(0,True)
    def change(parent,mode='random'):
        nonlocal hypot
        i,j=rng.randrange(n),rng.randrange(n)
        delta=tuple(rng.randrange(p) for _ in range(C+1))
        if mode=='zero':
            delta=(0,)*(C+1)
        assign=mode=='assign'
        v=sj.assign(parent,i,j,delta) if assign else sj.add(parent,i,j,delta)
        snapshots.append(update(snapshots[parent],i,j,delta,p,assign))
        assert v==len(snapshots)-1
        check(v,all_pairs=v%17==0)
        if not assign and v%11==0:
            assert sj.determinant_after(parent,i,j,delta)==truth[v][1]
            hypot+=1
        if v%10==0:
            check(rng.randrange(v+1),True)
        return v
    # A long spine materializes several checkpoint levels.
    spine=[0]
    for d in range(1,5*B+3):
        spine.append(change(spine[-1], 'zero' if d%9==0 else 'random'))
    # Fanout exactly before both checkpoint boundaries; no duplicate rebuilds.
    for dep in sorted({2*b-1,2*B-1,3*B-1,4*B-1}):
        old=(sj.micro_builds,sj.major_builds)
        for _ in range(15):
            change(spine[dep])
        assert (sj.micro_builds,sj.major_builds)==old
    # Many different branches, including new checkpoints and shared replay prefixes.
    for _ in range(6):
        v=spine[rng.randrange(len(spine))]
        for j in range(2*B+1):
            v=change(v, 'assign' if j%5==0 else 'random')
    for j in range(55):
        change(rng.randrange(len(snapshots)), 'assign' if j%7==0 else 'random')
    for v in rng.sample(range(len(snapshots)),min(20,len(snapshots))):
        check(v,True)
    stats=sj.audit();stats.update(p=p,K=K,C=C,b=b,B=B,entry_checks=q,hypothetical_checks=hypot)
    return stats


if __name__=='__main__':
    totals={k:0 for k in ['updates','minor','major','descriptors','entry_checks','hypothetical_checks']}
    for case in [(2,4,2,2,4,51),(3,3,1,1,3,82),(101,5,0,3,6,93),(5,3,2,2,2,94)]:
        stats=run_case(*case)
        print(stats)
        for k in totals:totals[k]+=stats[k]
    print('TOTAL',totals)
    print('PASS: all independent determinant, trace, walk, hypothetical, and replay-budget checks')
