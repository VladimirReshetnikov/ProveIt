"""Weighted asymmetric nonbacktracking tests; exact integers before reduction."""
from nonbacktracking import WeightedNonbacktrackingJet
import random
from verify import series_mul


def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(a,b): return tuple(sum(a[i]*b[k-i] for i in range(k+1)) for k in range(len(a)))


def oracle(A,K,C,p):
    n=len(A); zero=(0,)*(C+1); one=(1,)+(0,)*C
    arcs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    m=len(arcs); weights=[A[i][j] for i,j in arcs]
    nexts=[[j for j,(c,d) in enumerate(arcs) if b==c and a!=d] for a,b in arcs]
    def step(v):
        out=[zero]*m
        for i in range(m):
            for j in nexts[i]:out[j]=add(out[j],mul(v[i],weights[j]))
        return out
    W=[[[one if i==j else zero]+[zero]*K for j in range(n)] for i in range(n)]
    for s in range(n):
        v=[weights[j] if a==s else zero for j,(a,b) in enumerate(arcs)]
        for k in range(1,K+1):
            for j,(a,b) in enumerate(arcs): W[s][b][k]=add(W[s][b][k],v[j])
            v=step(v)
    T=[(m,)+(0,)*C]+[zero]*K
    for s in range(m):
        v=[one if i==s else zero for i in range(m)]
        for k in range(1,K+1):
            v=step(v);T[k]=add(T[k],v[s])
    D=[one]
    for k in range(1,K+1):
        d=zero
        for j in range(1,k+1):d=add(d,mul(D[k-j],T[j]))
        assert all(x%k==0 for x in d)
        D.append(tuple(-x//k for x in d))
    flat=lambda x:tuple(z%p for a in x for z in a)
    return [[flat(a) for a in row] for row in W],flat(T),flat(D)


def run(p,K,C,seed):
    n=4;rng=random.Random(seed)
    val=lambda:tuple(rng.randrange(p) if rng.random()<.6 else 0 for _ in range(C+1))
    A=[[val() if i!=j else (0,)*(C+1) for j in range(n)] for i in range(n)]
    nb=WeightedNonbacktrackingJet(A,p,K,C,b=2,B=4);snap=[A];truth=[];checks=0
    def check(v,all_pairs=False):
        nonlocal checks
        if v==len(truth):truth.append(oracle(snap[v],K,C,p))
        W,T,D=truth[v]
        assert nb.v[v].traces==T and nb.v[v].det==D,(v,'det/trace')
        assert series_mul(D,nb.v[v].zeta,p,K,C)==nb.r.one
        assert nb.zeta_coefficient(v,0,0)==1
        pairs=[(i,j) for i in range(n) for j in range(n)] if all_pairs else [(rng.randrange(n),rng.randrange(n))]
        for i,j in pairs:
            assert nb.entry(v,i,j)==W[i][j],(v,i,j,'walk')
            checks+=1
    check(0,True)
    for t in range(75):
        v=t if t<25 else rng.randrange(len(snap));i,j=rng.sample(range(n),2);w=val()
        v2=nb.assign(v,i,j,w);a=[row[:] for row in snap[v]];a[i][j]=w;snap.append(a)
        assert v2==len(snap)-1
        check(v2,v2%9==0)
        if v2%7==0:check(rng.randrange(v2+1),True)
    return {'p':p,'K':K,'C':C,'arc_edits':len(snap)-1,'entry_checks':checks,**nb.core.audit()}

if __name__=='__main__':
    for case in [(2,4,2,71),(3,4,1,82),(101,3,0,3)]:print(run(*case))
    print('PASS: weighted, asymmetric, cost-marked nonbacktracking tests')
