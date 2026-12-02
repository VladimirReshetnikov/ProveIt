"""Deterministic exact regression checks. Run python3 verify.py."""
from reference import *
from itertools import combinations, product
from random import Random
from fractions import Fraction

rng=Random(20261202)
counts=defaultdict(int)
# Verify cover/ancestor identity for non-power-of-two horizons too.
for n in range(1,40):
    p=pad(n)
    for l in range(n+1):
        for r in range(l,n+1):
            C=set(cover(l,r,p))
            for t in range(n):
                assert len(C.intersection(ancestors(t,p)))==int(l<=t<r)
                counts['dyadic_stabbing_identities']+=1

def get_versions(par,changes):
    out=[]
    for u,p in enumerate(par):
        m={} if p<0 else dict(out[p])
        for i,k,w in changes[u]: m[i,k]=w
        out.append(m)
    return out

def mk_history(n):
    par=[-1]+[rng.randrange(u) for u in range(1,n)]
    c=[[(rng.randrange(4),rng.randrange(5),rng.randint(-4,4)) for _ in range(rng.randrange(7))] for u in range(n)]
    return par,c

for _ in range(500):
    pa,ca=mk_history(rng.randint(1,15)); pb,cb=mk_history(rng.randint(1,15))
    VA,VB=get_versions(pa,ca),get_versions(pb,cb)
    qs=[(rng.randrange(5),rng.randrange(5),rng.randrange(len(pa)),rng.randrange(len(pb))) for _ in range(24)]
    expected=[sum(VA[u].get((i,k),0)*VB[v].get((j,k),0) for k in range(5)) for i,j,u,v in qs]
    assert version_queries(pa,ca,pb,cb,qs)==expected
    d=rng.randrange(1,6)
    assert version_queries(pa,ca,pb,cb,qs,lambda A,B,W:masked_heavy_light(A,B,W,d))==expected
    if _<50: assert version_queries(pa,ca,pb,cb,qs,masked_bitplanes)==expected
    counts['branch_version_queries']+=len(qs)
    counts['branch_instances_bitplanes']+=int(_<50)

for _ in range(300):
    na,nb=rng.randint(1,20),rng.randint(1,20)
    A=[(rng.randrange(4),rng.randrange(5),rng.randrange(na),rng.randint(-3,3)) for _ in range(40)]
    B=[(rng.randrange(4),rng.randrange(5),rng.randrange(nb),rng.randint(-3,3)) for _ in range(40)]
    qs=[]
    for j in range(20):
        l,r=sorted([rng.randrange(na+1),rng.randrange(na+1)])
        a,b=sorted([rng.randrange(nb+1),rng.randrange(nb+1)])
        qs.append((rng.randrange(5),rng.randrange(5),l,r,a,b))
    expected=[sum(sum(w for x,y,t,w in A if x==i and y==k and l<=t<r)*sum(w for x,y,t,w in B if x==j and y==k and a<=t<b) for k in range(5)) for i,j,l,r,a,b in qs]
    assert window_queries(A,na,B,nb,qs)==expected
    counts['window_queries']+=len(qs)


def brute_total(n,G):
    return sum(G.get((a,b),0)*G.get((a,c),0)*G.get((b,c),0) for a,b,c in combinations(range(n),3))

def verify_trace(n,initial,updates):
    G=dict(initial); expected=[brute_total(n,G)]
    for u,v,w in updates:
        G[u,v]=w; expected.append(brute_total(n,G))
    assert triangle_trace(initial,updates)==expected
    counts['triangle_trace_states']+=len(expected)

# Exhaust every simple 4-vertex graph and every single toggle.
E=list(combinations(range(4),2))
for bits in product((0,1),repeat=len(E)):
    initial=dict(zip(E,bits))
    for u,v in E:
        verify_trace(4,initial,[(u,v,1-initial[u,v])])
        counts['exhaustive_single_toggles']+=1
for _ in range(350):
    n=rng.randint(2,9); E=list(combinations(range(n),2))
    G={e:rng.randint(-2,3) for e in E if rng.random()<.5}
    U=[(*rng.choice(E),rng.randint(-3,3)) for _ in range(rng.randrange(31))]
    verify_trace(n,G,U)
    counts['random_weighted_traces']+=1

# Reverse reduction: initial tripartite path graph, insert then remove query edge.
for _ in range(200):
    n=rng.randint(2,8); E=list(combinations(range(n),2)); G={e for e in E if rng.random()<.5}
    adj={(u,v) for a,b in G for u,v in [(a,b),(b,a)]}
    init={}
    # copies L=0..n-1, M=n..2n-1, R=2n..3n-1
    for u,v in adj:
        init[u,n+v]=1; init[n+v,2*n+u]=1
    Q=sorted(G); U=[(i,2*n+j,w) for i,j in Q for w in [1,0]]
    # Stronger variant: start empty; build the bipartite graph, then insert
    # every query edge without removing previously inserted query edges.
    build=[(i,j,w) for (i,j),w in sorted(init.items())]
    append=[(i,2*n+j,1) for i,j in Q]
    monotone=triangle_trace({},build+append)
    assert all(x==0 for x in monotone[:len(build)+1])
    for q,(i,j) in enumerate(Q):
        assert monotone[len(build)+q+1]-monotone[len(build)+q]==sum((i,s) in adj and (j,s) in adj for s in range(n))
    vals=triangle_trace(init,U)
    assert vals[0]==0 and all(vals[2*k+2]==0 for k in range(len(Q)))
    for k,(i,j) in enumerate(Q):
        assert vals[2*k+1]==sum((i,s) in adj and (j,s) in adj for s in range(n))
        counts['reverse_reduction_edges']+=1

w=Fraction(9,4); d=(w-1)/(w+1); exponent=1+d
assert d==Fraction(5,13) and exponent==Fraction(18,13) and w*(1-d)==exponent
for k in sorted(counts): print(f'{k}: {counts[k]}')
print('threshold exponent:',d,'total exponent:',exponent)
print('PASS: all exact comparisons; reference uses naive dense multiplication.')
