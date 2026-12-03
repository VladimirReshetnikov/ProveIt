"""Deterministic regression checks against explicit spin/bit enumeration."""
from reference import *
import random
from collections import Counter

rng=random.Random(20261201)
checks=Counter()

def test(w,es,force=None):
    want=brute(w,es); c=core(w,es)
    assert F(c.scalar,c.denominator)*brute(c.w,c.es)==want
    checks['core vs direct']+=1
    assert solve(w,es,force)==want,(w,es,want,solve(w,es,force))
    checks['signed CRT + compressed rank labels']+=1
    if c.es:
        wantcore=brute(c.w,c.es)
        assert rank_sum(c.w,c.es)==wantcore
        checks['exact rational rank expansion']+=1
        for p in (2,3,5):
            assert rank_sum(c.w,c.es,p)==int(wantcore)%p
            checks['finite-field rank drop / reduction']+=1
    return c

def rmat(a,b):return [[rng.randint(-3,3) for _ in range(b)] for _ in range(a)]

def factor(a,b,r):
    U=rmat(a,r);V=rmat(b,r)
    return [[sum(U[i][k]*V[j][k] for k in range(r)) for j in range(b)] for i in range(a)]

# Empty graph, zero, isolates, parallel edges and asymmetric path suppression.
test({},[])
test({0:[-1,1]},[])
test({0:[0,0],1:[1]},[Edge(0,1,[[3],[2]])])
test({0:[1,2],1:[3,4]},[Edge(1,0,[[1,2],[3,4]]),Edge(0,1,[[2,1],[1,-2]])])
test({0:[1,2],1:[2,3,4],2:[5,6]},[Edge(1,0,[[1,2],[3,4],[4,5]]),Edge(1,2,[[4,3],[2,1],[1,2]])])
# Non-power-of-two rank and cancellations, forced branching on high degree.
A=[[2,1,0],[0,3,1],[1,0,2]]
K4=[Edge(i,j,A) for i in range(4) for j in range(i+1,4)]
c=test({i:[1,-2,3] for i in range(4)},K4)
assert len(c.es)==6 and all(len(rank_parts(e.a)[0])==3 for e in c.es)
checks['rank-three core']+=1
test({i:[1,2,3] for i in range(4)},K4,force=1)
checks['forced heavy branch']+=1
# Exact large-bit entries; distinct rational denominators and signed counts.
w={i:[F(1,3),F(-2,7)] for i in range(4)}
E=[Edge(i,j,[[F(2**80+3,5),F(-5,11)],[F(3,17),F(7,13)]]) for i in range(4) for j in range(i+1,4)]
test(w,E)
# Dense rank-one background plus a core containing path subdivisions.
w={i:[1,2] for i in range(6)}
E=[Edge(i,j,[[2,4],[3,6]]) for i in range(6) for j in range(i+1,6)]
E.extend([Edge(i,j,[[1,2],[3,5]]) for i in range(4) for j in range(i+1,4)])
c=test(w,E); assert len(c.w)==4 and len(c.es)==6
checks['dense separable background']+=1
# Random small multigraphs, many of them reducible. Keep n modest for enumeration.
for t in range(65):
    n=rng.randint(1,5);q=[rng.randint(1,3) for _ in range(n)]
    w={i:[F(rng.randint(-3,3),rng.randint(1,3)) for _ in range(q[i])] for i in range(n)}
    E=[]
    for i in range(n):
        for j in range(i+1,n):
            if rng.random()<.57:
                r=rng.randint(1,min(q[i],q[j]))
                M=factor(q[i],q[j],r) if t%3==0 else rmat(q[i],q[j])
                if rng.random()<.5:E.append(Edge(j,i,tr(M)))
                else:E.append(Edge(i,j,M))
    if n>=2 and t%7==0:E.append(Edge(0,1,rmat(q[0],q[1])))
    test(w,E,force=2 if t%9==0 else None)
# Dense enough to survive reductions and test modular ranks repeatedly.
for t in range(22):
    n=4;q=[2]*n
    w={i:[rng.choice([-3,-2,1,2,3]),rng.choice([-3,-2,1,2,3])] for i in range(n)}
    E=[Edge(i,j,rmat(2,2)) for i in range(n) for j in range(i+1,n)]
    test(w,E,force=2 if t%4==0 else None)
# Padded clique contractions for arbitrary groupings (including empty groups).
for t in range(55):
    n=rng.randint(2,5);vs=list(range(n));m=rng.randint(0,6)
    edges=[tuple(rng.sample(vs,2)) for _ in range(m)]
    tables={v:{b:rng.randint(-4,4) for b in product((0,1),repeat=sum(v in e for e in edges))} for v in vs}
    group={v:rng.randrange(3) for v in vs}
    assert tensor_grouped(edges,vs,tables,group,3)==tensor_direct(edges,vs,tables)
    checks['grouping and zero padding']+=1
# Verify reverse reconstruction as a probability identity on a small instance.
w={i:[1+i,2+i] for i in range(6)}
E=[Edge(i,j,[[1,2],[3,5]]) for i in range(4) for j in range(i+1,4)]
E += [Edge(4,0,[[2,1],[1,3]]),Edge(4,5,[[1,1],[2,4]]),Edge(3,5,[[3,2],[1,1]])]
c=core(w,E);z=brute(w,E)
for vals in product((0,1),repeat=6):
    x=dict(enumerate(vals));coremass=prod(c.w[v][x[v]] for v in c.w)*prod(e.a[x[e.u]][x[e.v]] for e in c.es)
    prob=F(coremass,brute(c.w,c.es))
    for record in reversed(c.log):
        if record[0]!='vertex':continue
        _,v,a,inc=record
        masses=[a[i]*prod(A[x[u]][i] for u,A in inc) for i in range(len(a))]
        prob*=F(masses[x[v]],sum(masses))
    orig=prod(w[v][x[v]] for v in w)*prod(e.a[x[e.u]][x[e.v]] for e in E)
    assert prob==F(orig,z)
    checks['reverse sampling probability identity']+=1
for k,v in sorted(checks.items()):print(f'{k}: {v}')
print('TOTAL:',sum(checks.values()),'checks passed')
print('Seed: 20261201. Exhaustive finite backends; no performance claim.')
