"""Deterministic random and adversarial exact checks (standard library only)."""
from random import Random
from forkflow import ForkFlow, closure, rebuild, ordered, row_factors, row_entry

rng = Random(20261203)
checks = dict(versions=0, path_entries=0, block_entries=0, derivatives=0,
              checkpoint_entries=0, scenario_cases=0, hessian_entries=0, gate_cases=0, matrix_chain_entries=0,
              jobs=0, finished=0, max_ready_walk=0, max_quantum_units=0)


def apply(a, changes, p):
    a = [row[:] for row in a]
    for i,j,d in changes:
        a[i][j] = (a[i][j]+d)%p
    return a


def run(n,b,p):
    a = [[rng.randrange(p) if i<j and rng.random()<.65 else 0 for j in range(n)] for i in range(n)]
    f=ForkFlow(a,b,p); snapshots=[a]
    def insert(v, e, assignment=False):
        i,j,d=e
        if assignment:
            w=f.assign(v,i,j,d); d-=snapshots[v][i][j]
        else:
            w=f.add(v,i,j,d)
        assert w==len(snapshots)
        snapshots.append(apply(snapshots[v],[(i,j,d)],p)); checks['versions']+=1
        assert f.weight(w,i,j)==snapshots[w][i][j]
        return w
    def edge():
        i,j=sorted(rng.sample(range(n),2));return i,j,rng.randrange(-p,p+1)
    # Deep path, then replay near the scheduling threshold and from the root.
    v=0
    for _ in range(12*b+4): v=insert(v,edge(),rng.random()<.5)
    for _ in range(20):
        q=insert(max(0,2*b-1),edge())
        for _ in range(3*b+1): q=insert(q,edge())
    for _ in range(110): insert(rng.randrange(len(snapshots)),edge(),rng.random()<.5)
    f.audit()
    for idx,ver in enumerate(f.v):
        if ver.mark and ver.mark.ready:
            expected=closure(snapshots[idx],p)
            assert [list(r) for r in ver.mark.dense]==expected
            checks['checkpoint_entries']+=n*n
    for _ in range(85):
        v=rng.randrange(len(snapshots)); extra=[edge() for _ in range(rng.randrange(2*b+2))]
        if extra and rng.random()<.6: extra += [extra[0],(extra[0][0],extra[0][1],-extra[0][2])]
        actual=apply(snapshots[v],extra,p); expected=closure(actual,p)
        s,t=rng.randrange(n),rng.randrange(n)
        assert f.transfer(v,s,t,extra)==expected[s][t];checks['path_entries']+=1
        rr=[rng.randrange(n) for _ in range(3)];cc=[rng.randrange(n) for _ in range(4)]
        assert f.block(v,rr,cc,extra)==[[expected[i][j] for j in cc] for i in rr];checks['block_entries']+=12
        cand=[edge()[:2] for _ in range(8)]
        val,ders=f.sensitivity(v,s,t,cand,extra)
        assert val==expected[s][t]
        for (i,j),der in zip(cand,ders):
            plus=closure(apply(actual,[(i,j,1)],p),p)[s][t]
            assert der==(plus-val)%p;checks['derivatives']+=1
        if _ < 10:
            capsule=f.compile_scenario(v,s,t,cand)
            for trial in range(4):
                ds=[rng.randrange(-p,p+1) for e in cand]
                assert capsule.evaluate(ds)==closure(apply(snapshots[v],[(i,j,d) for (i,j),d in zip(cand,ds)],p),p)[s][t]
                checks['scenario_cases']+=1
        if _ < 10:
            ccand=cand[:3]
            hess=f.hessian(v,s,t,ccand,extra)
            for u,(i,j) in enumerate(ccand):
                for w,(a,b) in enumerate(ccand):
                    both=closure(apply(actual,[(i,j,1),(a,b,1)],p),p)[s][t]
                    one=closure(apply(actual,[(i,j,1)],p),p)[s][t]
                    two=closure(apply(actual,[(a,b,1)],p),p)[s][t]
                    assert hess[u][w]==(both-one-two+val)%p
                    checks['hessian_entries']+=1
        assert f.transfer(v,s,t)==closure(snapshots[v],p)[s][t];checks['path_entries']+=1
    f.audit();checks['jobs']+=f.jobs;checks['finished']+=f.finished
    checks['max_ready_walk']=max(checks['max_ready_walk'],f.max_walk)
    checks['max_quantum_units']=max(checks['max_quantum_units'],f.max_quantum)


def gates():
    for p in [2,101]:
        for n in range(3,9):
            a=[[rng.randrange(p) if i<j else 0 for j in range(n)] for i in range(n)]
            split=[[0]*(2*n) for _ in range(2*n)]
            for i in range(n):
                split[2*i][2*i+1]=1
                for j in range(i+1,n):split[2*i+1][2*j]=a[i][j]
            f=ForkFlow(split,2,p)
            for _ in range(15):
                forbidden=set(rng.sample(range(1,n-1),rng.randrange(n-1)))
                e=[(2*i,2*i+1,-1) for i in forbidden]
                masked=[row[:] for row in a]
                for i in forbidden:
                    for j in range(n):masked[i][j]=masked[j][i]=0
                assert f.transfer(0,0,2*n-1,e)==closure(masked,p)[0][n-1];checks['gate_cases']+=1


def mm(a,b,p):
    return [[sum(a[i][k]*b[k][j] for k in range(len(b)))%p for j in range(len(b[0]))] for i in range(len(a))]


def chains():
    for p in [2,101]:
        for L,d in [(3,4),(5,3),(2,6)]:
            A=[[[rng.randrange(p) for _ in range(d)] for _ in range(d)] for _ in range(L)]
            n=(L+1)*d;adj=[[0]*n for _ in range(n)]
            for l in range(L):
                for i in range(d):
                    for j in range(d):adj[l*d+i][(l+1)*d+j]=A[l][i][j]
            f=ForkFlow(adj,3,p);vs=[(0,A)]
            for _ in range(25):
                v,mats=rng.choice(vs); k=rng.randrange(L);i,j=rng.randrange(d),rng.randrange(d);x=rng.randrange(p)
                w=f.assign(v,k*d+i,(k+1)*d+j,x)
                new=[[r[:] for r in mat] for mat in mats];new[k][i][j]=x;vs.append((w,new))
                l,r=sorted(rng.sample(range(L+1),2));c=new[l]
                for z in range(l+1,r):c=mm(c,new[z],p)
                assert f.block(w,range(l*d,(l+1)*d),range(r*d,(r+1)*d))==c
                checks['matrix_chain_entries']+=d*d
            f.audit()

for p in [2,3,101,1009]:
    for n,b in [(4,1),(7,2),(10,3),(12,6),(8,8)]:run(n,b,p)
gates();chains()
for k,v in checks.items(): print(f'{k}: {v}')
print('PASS: independent DAG DP, finite differences, gates, chains, arbitrary branching and checkpoint deadlines.')
