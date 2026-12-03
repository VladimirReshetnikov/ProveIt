"""Independent oriented-edge dynamic programming for the Ihara--Bass wrapper."""
from nonbacktracking import NonbacktrackingJet
import random
from verify import series_mul


def truth(A,K,p):
    n=len(A)
    arcs=[(i,j) for i in range(n) for j in range(n) if A[i][j]]
    m=len(arcs)
    nexts=[[j for j,(c,d) in enumerate(arcs) if b==c and a!=d] for a,b in arcs]
    # Exact integers before reduction. DP by oriented edges from every start.
    walks=[[[0]*(K+1) for _ in range(n)] for _ in range(n)]
    for s in range(n):
        walks[s][s][0]=1
        v=[int(a==s) for a,b in arcs]
        for k in range(1,K+1):
            for j,(a,b) in enumerate(arcs):
                walks[s][b][k]+=v[j]
            w=[0]*m
            for i in range(m):
                for j in nexts[i]:
                    w[j]+=v[i]
            v=w
    trace=[m]+[0]*K
    for s in range(m):
        v=[int(i==s) for i in range(m)]
        for k in range(1,K+1):
            w=[0]*m
            for i in range(m):
                for j in nexts[i]:
                    w[j]+=v[i]
            trace[k]+=w[s];v=w
    # Newton identities over Z, exact division BEFORE reducing modulo p.
    det=[1]
    for k in range(1,K+1):
        a=-sum(det[k-i]*trace[i] for i in range(1,k+1))
        assert a%k==0
        det.append(a//k)
    return [[[x%p for x in a] for a in r] for r in walks],tuple(x%p for x in trace),tuple(x%p for x in det)


def test(p,K,b,B,seed):
    rng=random.Random(seed);n=5
    A=[[0]*n for _ in range(n)]
    for i,j in [(0,1),(1,2),(2,0),(2,3)]:A[i][j]=A[j][i]=1
    nb=NonbacktrackingJet(A,p,K,b,B);snap=[A];oracle=[];queries=0
    def check(v,all_pairs=False):
        nonlocal queries
        if v==len(oracle):oracle.append(truth(snap[v],K,p))
        w,t,d=oracle[v]
        assert nb.v[v].det==d,(v,'det')
        assert nb.v[v].traces==t,(v,'trace')
        assert series_mul(d,nb.v[v].zeta,p,K,0)==nb.r.one
        assert nb.zeta_coefficient(v,0)==1
        assert tuple(nb.cyclic_closed(v,k) for k in range(K+1))==t
        assert tuple(nb.characteristic(v,k) for k in range(K+1))==d
        pairs=[(i,j) for i in range(n) for j in range(n)] if all_pairs else [tuple(rng.sample(range(n),2))]
        for i,j in pairs:
            assert nb.entry(v,i,j)==tuple(w[i][j]),(v,i,j,'walk')
            queries+=1
    check(0,True)
    def edit(parent):
        i,j=rng.sample(range(n),2)
        v=nb.toggle(parent,i,j)
        a=[row[:] for row in snap[parent]];a[i][j]^=1;a[j][i]^=1;snap.append(a)
        check(v, v%13==0)
        if v%9==0:check(rng.randrange(v+1),True)
        return v
    spine=[0]
    for k in range(25):spine.append(edit(spine[-1]))
    for d in [2,3,7,12]:
        for _ in range(9):edit(spine[d])
    for _ in range(45):edit(rng.randrange(len(snap)))
    for v in rng.sample(range(len(snap)),10):check(v,True)
    return {'field':p,'K':K,'graph_edits':len(snap)-1,'entry_checks':queries,**nb.core.audit()}

if __name__=='__main__':
    for case in [(2,6,2,4,31),(3,5,3,6,49),(101,5,2,2,71),(5,1,1,2,82)]:
        print(test(*case))
    print('PASS: nonbacktracking walk, cyclic closed-walk, and Ihara characteristic coefficients')
