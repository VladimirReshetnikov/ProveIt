#!/usr/bin/env python3
"""Finite exact sanity checks of reductions in paper.tex; NOT an FPRAS implementation."""
from itertools import product, combinations
from random import Random

rng = Random(20261201)

def subsets(n): return range(1 << n)
def indices(s,n): return (i for i in range(n) if s >> i & 1)
def subtotal(x,s): return sum(x[i] for i in indices(s,len(x)))
def subm(r):
    return all(r[s]+r[t]>=r[s&t]+r[s|t] for s in range(len(r)) for t in range(len(r)))
def rank(r):
    return r[0]==0 and subm(r) and all(r[s]<=r[t] for s in range(len(r)) for t in range(len(r)) if s&t==s)
def base(x,r): return sum(x)==r[-1] and all(subtotal(x,s)<=r[s] for s in range(len(r)))
def comps(R,n):
    if n==0:
        if R==0: yield ()
    elif n==1: yield (R,)
    else:
        for k in range(R+1):
            for x in comps(R-k,n-1): yield (k,)+x

def bases(r,n): return {x for x in comps(r[-1],n) if base(x,r)}
def coverage(n,items): return [sum(c for mask,c in items if mask&s) for s in subsets(n)]
def closure(h):
    if min(h)<0: return None
    return [min(h[t] for t in range(len(h)) if t&s==s) for s in range(len(h))]
def box_rank(r,a,b):
    d=tuple(v-u for u,v in zip(a,b)); h=[r[s]-subtotal(a,s) for s in range(len(r))]
    s=closure(h)
    if s is None: return None
    q=[min(s[w]+subtotal(d,t^w) for w in range(len(r)) if w&t==w) for t in range(len(r))]
    assert rank(q)
    return q if q[-1]==h[-1] else None

def face_rank(r,w):
    blocks=[sum(1<<i for i in range(len(w)) if w[i]==v) for v in sorted(set(w))]
    out=[]
    for t in range(len(r)):
        p=0; a=0
        for b in blocks:
            a+=r[p|(t&b)]-r[p];p|=b
        out.append(a)
    assert rank(out)
    return out

def D(n,edges,f):
    y=[0]*n
    for (t,h),v in zip(edges,f): y[t]-=v;y[h]+=v
    return tuple(y)

def check_flow(n,edges,l,u,g):
    assert subm(g) and g[0]==g[-1]==0
    m=len(edges);c=tuple(b-a for a,b in zip(l,u));R=sum(c); dl=D(n,edges,l)
    b=tuple(sum(c[e] for e,(t,h) in enumerate(edges) if t==v) for v in range(n))
    H=[g[s]-subtotal(dl,s)+subtotal(b,s) for s in subsets(n)]
    s=closure(H)
    allf=set(product(*(range(a,b+1) for a,b in zip(l,u))))
    direct={f for f in allf if base(D(n,edges,f),g)}
    patterns={D(n,edges,f) for f in direct}
    if s is None:
        assert not direct;return len(direct),len(patterns)
    assert rank(s)
    pi=tuple(v for t,h in edges for v in (h,t))
    r1=coverage(2*m,[((3<<(2*e)),c[e]) for e in range(m)])
    def image_mask(T):
        return sum(1<<v for v in set(pi[i] for i in indices(T,len(pi))))
    r2=[s[image_mask(T)] for T in subsets(2*m)]
    assert rank(r1) and rank(r2)
    def encode(f): return tuple(x for e,v in enumerate(f) for x in (v-l[e],c[e]-(v-l[e])))
    def decode(x): return tuple(l[e]+x[2*e] for e in range(m))
    if r2[-1]!=R: assert not direct
    else:
        port_solutions={encode(f) for f in allf if base(encode(f),r1) and base(encode(f),r2)}
        assert {decode(x) for x in port_solutions}==direct
        assert len(port_solutions)==len(direct)
        # Independently enumerate all nonnegative vectors of total R in tiny cases.
        if m<=3 and R<=5:
            assert port_solutions=={x for x in comps(R,2*m) if base(x,r1) and base(x,r2)}
    k=coverage(n,[((1<<t)|(1<<h),c[e]) for e,(t,h) in enumerate(edges)])
    assert rank(k)
    pp={tuple(z[v]+dl[v]-b[v] for v in range(n)) for z in comps(R,n) if base(z,k) and base(z,s)}
    assert pp==patterns
    # Cut-rank representation of the entire box image.
    q=[subtotal(dl,S)+sum(c[e] for e,(t,h) in enumerate(edges) if S>>h&1 and not S>>t&1) for S in subsets(n)]
    assert subm(q)
    image={D(n,edges,f) for f in allf}
    assert image=={tuple(z[v]+dl[v]-b[v] for v in range(n)) for z in comps(R,n) if base(z,k)}
    assert all(base(y,q) for y in image)
    return len(direct),len(patterns)

def test_flows():
    totalf=totaly=0
    for i in range(160):
        n=rng.randint(1,4);m=rng.randint(0,4)
        edges=[(rng.randrange(n),rng.randrange(n)) for _ in range(m)]
        l=tuple(rng.randint(-1,1) for _ in edges);u=tuple(a+rng.randint(0,2) for a in l)
        # Fully submodular signed rank: weighted coverage plus modular shift with total zero.
        items=[(rng.randrange(1,1<<n),rng.randrange(3)) for _ in range(rng.randrange(4))]
        r=coverage(n,items); shift=[rng.randint(-2,2) for _ in range(n-1)];shift.append(-r[-1]-sum(shift))
        g=[r[s]+subtotal(shift,s) for s in subsets(n)]
        a,b=check_flow(n,edges,l,u,g);totalf+=a;totaly+=b
    print(f'160 random signed submodular-flow instances: {totalf} feasible flows, {totaly} distinct balances; all exact comparisons passed.')

def test_crossing():
    nonfull=0; nonempty=0
    for trial in range(80):
        n=3
        g=[0]+[rng.randrange(-2,5) for _ in range(6)]+[0]
        # Crossing-submodularity is vacuous on 3 vertices.
        ylist=[y for y in product(*(range(-g[7^(1<<v)],g[1<<v]+1) for v in range(3))) if base(y,g)]
        if not ylist: continue
        nonempty+=1
        nonfull+=not subm(g)
        gs=[max(subtotal(y,s) for y in ylist) for s in subsets(n)]
        assert subm(gs) and gs[-1]==0 and gs[0]==0
        edges=[(0,1),(1,2),(2,0)]
        ff=[f for f in product(range(-1,3),repeat=3) if base(D(n,edges,f),g)]
        assert ff==[f for f in product(range(-1,3),repeat=3) if base(D(n,edges,f),gs)]
        a,b=check_flow(n,edges,(-1,)*3,(2,)*3,gs); assert a==len(ff)
    print(f'80 crossing-function trials: {nonempty} nonempty base polytopes, including {nonfull} non-fully-submodular inputs; truncation checks passed.')

def test_faces_boxes_convex():
    certs=0; box_tests=0
    for trial in range(200):
        n=rng.randint(1,4);R=rng.randint(0,5)
        rs=[coverage(n,[(rng.randrange(1,1<<n),1) for _ in range(R)]) for _ in range(2)]
        bs=[bases(r,n) for r in rs]
        a,b=[tuple(rng.randrange(-2,3) for _ in range(n)) for _ in range(2)]
        dot=lambda w,x:sum(v*k for v,k in zip(w,x))
        fs=[face_rank(r,w) for r,w in zip(rs,[a,b])]
        faces=[bases(r,n) for r in fs]
        for j,w in enumerate([a,b]):
            val=min(dot(w,x) for x in bs[j]);assert faces[j]=={x for x in bs[j] if dot(w,x)==val}
        lo=tuple(rng.randint(0,R) for _ in range(n));hi=tuple(rng.randint(v,R) for v in lo)
        for j in range(2):
            direct={x for x in bs[j] if all(v<=k<=w for k,v,w in zip(x,lo,hi))}
            q=box_rank(rs[j],lo,hi)
            got=set() if q is None else {tuple(v+k for v,k in zip(lo,y)) for y in bases(q,n)}
            assert direct==got;box_tests+=1
        shared=faces[0]&faces[1]
        if not shared: continue
        # Build an exact dual certificate with a known common exposed base.
        x0=min(shared)
        lo=tuple(rng.randint(0,x) for x in x0);hi=tuple(rng.randint(x,R) for x in x0)
        phi=lambda i,k:(a[i]+b[i])*k+max(0,lo[i]-k,k-hi[i])
        obj=lambda x:sum(phi(i,k) for i,k in enumerate(x))
        feasible=bs[0]&bs[1];opt=min(map(obj,feasible));direct={x for x in feasible if obj(x)==opt}
        expected={x for x in shared if all(v<=k<=w for k,v,w in zip(x,lo,hi))}
        assert direct==expected
        qs=[box_rank(r,lo,hi) for r in fs];assert all(q is not None for q in qs)
        got={tuple(v+k for v,k in zip(lo,y)) for y in bases(qs[0],n)&bases(qs[1],n)}
        assert got==direct; certs+=1
    print(f'200 random rank-pair trials: {box_tests} box tests, 400 exposed-face tests, {certs} convex dual certificates; passed.')

def test_two_networks():
    for trial in range(80):
        n=rng.randint(1,4);data=[]
        for j in range(2):
            edges=[(rng.randrange(n),rng.randrange(n)) for _ in range(rng.randrange(4))]
            l=tuple(rng.randrange(-1,2) for _ in edges);c=tuple(rng.randrange(3) for _ in edges);dl=D(n,edges,l)
            q=[subtotal(dl,S)+sum(c[e] for e,(t,h) in enumerate(edges) if S>>h&1 and not S>>t&1) for S in subsets(n)]
            ys={D(n,edges,f) for f in product(*(range(v,v+w+1) for v,w in zip(l,c)))}
            data.append((q,ys))
        q1,q2=data[0][0],data[1][0]
        a=tuple(max(0,q1[((1<<n)-1)^(1<<v)],q2[((1<<n)-1)^(1<<v)]) for v in range(n))
        ranks=[[q[S]+subtotal(a,S) for S in subsets(n)] for q,_ in data]
        assert all(rank(r) for r in ranks)
        common={tuple(k-v for k,v in zip(x,a)) for x in bases(ranks[0],n)&bases(ranks[1],n)}
        assert common==data[0][1]&data[1][1]
    print('80 random pairs of networks: distinct common imbalance count checked exactly.')

def matching_count(T,q):
    return sum(all(len({t[j] for t in group})==q for j in range(3)) for group in combinations(T,q))

def test_hardness():
    triples=list(product(range(2),repeat=3));promised=0
    for mask in range(1<<len(triples)):
        T=[t for i,t in enumerate(triples) if mask>>i&1];n=2+len(T)
        if any(not any(t[j]==v for t in T) for j in range(3) for v in range(2)): continue
        g=[]
        for j in (1,2):
            def val(s): return -sum(s>>i&1 for i in range(2))+len({T[i][j] for i in range(len(T)) if s>>(2+i)&1})
            g.append([val(s) for s in subsets(n)])
        # All these are modular+coverage, no need quadratic-size rank tests.
        assert all(r[-1]==r[0]==0 for r in g)
        ds=[D(n,[(t[0],i+2) for i,t in enumerate(T)],f) for f in product((0,1),repeat=len(T))]
        p=[{y for y in ds if base(y,r)} for r in g]
        if p[0] and p[1]: promised+=1
        assert len(p[0]&p[1])==matching_count(T,2)
    T=[(0,0,0),(0,1,1),(1,0,1),(1,1,0)]
    assert matching_count(T,2)==0
    assert all(any(len({t[0] for t in pair})==2 and len({t[j] for t in pair})==2 for pair in combinations(T,2)) for j in (1,2))
    print(f'All 256 subsets of the 2-by-2-by-2 triple universe considered; {promised} promised instances checked, plus the fixed no-instance.')

if __name__=='__main__':
    test_flows();test_crossing();test_faces_boxes_convex();test_two_networks();test_hardness()
    print('PASS: finite exact tests only; no claim of machine-checked general proof.')
