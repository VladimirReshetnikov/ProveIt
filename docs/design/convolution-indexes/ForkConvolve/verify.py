from forkconvolve import *
from itertools import product
import random, json
from pathlib import Path

rng=random.Random(20261203)
counts=dict(group_checks=0,nearest_checks=0,cross_queries=0,pair_queries=0,assignments=0,exhaustive_trees=0,real_time_quantum_checks=0)

def check_marks(ds):
    for v in range(len(ds.versions)):
        a=v
        while a not in ds.snap: a=ds.versions[a].parent
        assert ds.marks.nearest(v)==a
        assert ds.versions[v].depth-ds.versions[a].depth<2*ds.B
        counts['nearest_checks']+=1
    def rec(t):
        if not t: return
        assert abs(height(t.left)-height(t.right))<=1
        if t.left: assert t.left.parent is t
        if t.right: assert t.right.parent is t
        assert t.size==1+size(t.left)+size(t.right)
        assert t.total==total(t.left)+t.w+total(t.right)
        assert t.suffix==max(suffix(t.right),total(t.right)+t.w+suffix(t.left))
        rec(t.left); rec(t.right)
    rec(ds.marks.root)

def coeff(g,A,B,h,p): return sum(x*B[g.mul(g.inv(i),h)] for i,x in enumerate(A))%p

def cross(g,p,B,parents):
    A=[rng.randrange(p) for _ in range(g.n)]; ds=CrossFork(g,A,p,B); V=[A]
    for par in parents:
        i=rng.randrange(g.n); x=rng.randrange(p); a=V[par].copy()
        if rng.randrange(2): v=ds.assign(par,i,x); a[i]=x; counts['assignments']+=1
        else: v=ds.add(par,i,x); a[i]=(a[i]+x)%p
        V.append(a); assert v==len(V)-1
        for _ in range(8):
            q,r,h=rng.randrange(len(V)),rng.randrange(len(V)),rng.randrange(g.n)
            assert ds.query(q,r,h)==coeff(g,V[q],V[r],h,p)
            counts['cross_queries']+=1
        assert ds.get(v,i)==a[i]
        check_marks(ds)
    assert ds.rebuilds*B<=len(parents)
    return ds.rebuilds

def paired(g,p,B,parents,rt):
    a=[rng.randrange(p) for _ in range(g.n)]; b=[rng.randrange(p) for _ in range(g.n)]
    ds=PairFork(g,a,b,p,B,rt); V=[(a,b)]
    for par in parents:
        side=rng.randrange(2); i=rng.randrange(g.n); x=rng.randrange(p)
        z=[w.copy() for w in V[par]]
        if rng.randrange(2): v=ds.assign(par,side,i,x); z[side][i]=x; counts['assignments']+=1
        else: v=ds.add(par,side,i,x); z[side][i]=(z[side][i]+x)%p
        V.append(z); assert ds.get(v,side,i)==z[side][i]
        for _ in range(5):
            q,h=rng.randrange(len(V)),rng.randrange(g.n)
            assert ds.query(q,h)==coeff(g,*V[q],h,p)
            counts['pair_queries']+=1
        check_marks(ds)
        if rt: assert ds.max_steps<=ds.budget; counts['real_time_quantum_checks']+=1
    if not rt: assert ds.rebuilds*B<=len(parents)
    return ds.rebuilds

for g in [Cyclic(9),ExtraSpecial2(1),ExtraSpecial2(2)]:
    for x in range(g.n):
        assert g.mul(x,g.inv(x))==g.mul(g.inv(x),x)==0
        for y in range(g.n):
            for z in range(g.n):
                assert g.mul(g.mul(x,y),z)==g.mul(x,g.mul(y,z))
                counts['group_checks']+=1
# All 6-update recursive trees: 6! per threshold; 2 different scheduler modes.
for B in [1,2,3]:
    for parents in product(*(range(i) for i in range(1,7))):
        counts['exhaustive_trees']+=1
        cross(Cyclic(3),7,B,parents)
        paired(Cyclic(3),7,B,parents,True)
# Deep chains, star, mixed and adversarial re-forks from historical versions.
rebuilds=[]
for g in [Cyclic(11),ExtraSpecial2(1),ExtraSpecial2(2)]:
    for p in [2,101]:
        for B in [1,3,7]:
            for parents in [list(range(70)),[0]*70,[rng.randrange(i) for i in range(1,71)],
                            [i-1 if i%11<8 else max(0,i-11) for i in range(1,71)]]:
                rebuilds.append([g.n,p,B,cross(g,p,B,parents),paired(g,p,B,parents,False),paired(g,p,B,parents,True)])
counts['stress_histories']=len(rebuilds)
counts['cross_stress_rebuilds']=sum(x[3] for x in rebuilds)
counts['paired_stress_rebuilds']=sum(x[4] for x in rebuilds)
counts['realtime_stress_rebuilds']=sum(x[5] for x in rebuilds)
print(json.dumps(counts,indent=2)); print('PASS: all exact checks; schoolbook backend only.')
Path(__file__).with_name('counts.json').write_text(json.dumps(counts,indent=2)+'\n')
from backends import extraspecial_odd,extraspecial_two
backend_counts={'odd_backend_products':0,'char2_backend_products':0}
for m in [1,2,3]:
    g=ExtraSpecial2(m)
    for p in [2,3,101]:
        for _ in range(8):
            a=[rng.randrange(p) for _ in range(g.n)]; b=[rng.randrange(p) for _ in range(g.n)]
            if p==2:
                got=extraspecial_two(g,a,b); backend_counts['char2_backend_products']+=1
            else:
                got=extraspecial_odd(g,a,b,p); backend_counts['odd_backend_products']+=1
            assert got==convolution(g,a,b,p)
counts.update(backend_counts)
Path(__file__).with_name('counts.json').write_text(json.dumps(counts,indent=2)+'\n')
print(json.dumps(backend_counts,indent=2)); print('PASS: independent extraspecial static backends.')
