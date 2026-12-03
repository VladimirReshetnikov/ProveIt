from ranklens import *
from fractions import Fraction as F
from random import Random

P=1000003
rng=Random(20261203)

def brute_force(a,b,ell,p):
    m=len(a);n=len(a[0]);r=rank(a,p)
    if rank([list(row)+[b.get(i,0)] for i,row in enumerate(a)],p)>r:return 'inconsistent',None
    if rank([list(row) for row in a]+[[ell.get(j,0) for j in range(n)]],p)>r:return 'ambiguous',None
    # Solve with free variables zero; consistency already checked.
    z=[list(row)+[b.get(i,0)] for i,row in enumerate(a)]; piv=[];t=0
    for j in range(n):
        i=next((i for i in range(t,m) if z[i][j]%p),None)
        if i is None:continue
        z[t],z[i]=z[i],z[t];f=pow(z[t][j]%p,-1,p);z[t]=[x*f%p for x in z[t]]
        for i in range(m):
            if i!=t:
                f=z[i][j]%p;z[i]=[(x-f*y)%p for x,y in zip(z[i],z[t])]
        piv.append(j);t+=1
        if t==m:break
    return 'fixed',sum(ell.get(j,0)*z[i][-1] for i,j in enumerate(piv))%p

def brute_pair(a,b,p):
    return (rank([[(x-y)%p for x,y in zip(ar,br)] for ar,br in zip(a,b)],p),rank([list(ar)+list(br) for ar,br in zip(a,b)],p),rank(list(a)+list(b),p))

def apply(a,ed,p):
    a=[list(row) for row in a]
    for i,j,x in ed:a[i][j]=(a[i][j]+x)%p
    return a

def check_inv(idx,v):
    node=idx.versions[v];g=idx.gadget(node.a,node.d);c=node.inv;p=idx.p;n=len(g)
    assert all(sum(g[i][l]*c[l][j] for l in range(n))%p==int(i==j) for i in range(n) for j in range(n))

counts={'updates':0,'rank_after':0,'force':0,'pairs':0,'inverse_products':0,'switches':0,'nontrivial_detours':0}
# Dense identity-projection tests, rectangular and square matrices, singular and full rank.
for seed,(m,n) in enumerate([(1,1),(2,3),(3,2),(4,4),(5,4)]):
    a=zeros(m,n);idx=RankLens(a,P,seed=seed);truth=[a]
    for t in range(75):
        v=rng.randrange(len(truth)) if t%4 else len(truth)-1
        i=rng.randrange(m);j=rng.randrange(n)
        delta=(-truth[v][i][j] if t%3==0 else rng.choice([-2,-1,0,1,2]))
        w=idx.add(v,i,j,delta);truth.append(apply(truth[v],[(i,j,delta)],P));counts['updates']+=1
        assert idx.rank(w)==rank(truth[w],P)
        if t%15==0:check_inv(idx,w);counts['inverse_products']+=1
        for _ in range(3):
            v=rng.randrange(len(truth));s=rng.randrange(1,min(m,n)+1)
            ed=[(rng.randrange(m),rng.randrange(n),rng.choice([-2,-1,0,1,2])) for _ in range(s)]
            assert idx.rank_after(v,ed)==rank(apply(truth[v],ed,P),P);counts['rank_after']+=1
            b={i:rng.choice([-1,0,1])%P for i in range(m) if rng.randrange(2)}
            ell={j:rng.choice([-1,0,1])%P for j in range(n) if rng.randrange(2)}
            assert idx.force(v,b,ell)==brute_force(truth[v],b,ell,P);counts['force']+=1
            x=rng.randrange(len(truth));assert idx.pair(v,x,budget=idx.k)==brute_pair(truth[v],truth[x],P);counts['pairs']+=1
        # Nearby pair always uses the sparse route (when cap>=1).
        assert idx.pair(w,idx.versions[w].parent,budget=1)==brute_pair(truth[w],truth[idx.versions[w].parent],P);counts['pairs']+=1
    counts['switches']+=idx.switches;counts['nontrivial_detours']+=idx.detours
# Explicitly test endpoints with singular direct path: [[1,0],[0,1]] -> [[0,1],[1,0]].
c,t=detour(tuple(map(tuple,eye(2))),[(0,0,-1),(1,1,-1),(0,1,1),(1,0,1)],P)
assert c==((0,1),(1,0)) and t not in (0,1)
print('Detour example interpolation parameter:',t)
# Test actual sparse projection (one small layer, a collision-free selected seed).
# Cap 1: updates stay on a single ambient row, while rank-after and pair test rank 2.
a=zeros(8,9);idx=RankLens(a,P,seed=9,cap=1,layers=1,identity=False);truth=[a]
# Restrict to coordinates with distinct sampled buckets to make this deterministic test robust.
is_=[0];js=[];seen=set()
for j,row in enumerate(idx.T):
    h=next(iter(row))
    if h not in seen:js.append(j);seen.add(h)
for _ in range(24):
    v=rng.randrange(len(truth));j=rng.choice(js);d=rng.choice([-1,1]);w=idx.add(v,0,j,d)
    truth.append(apply(truth[v],[(0,j,d)],P));assert idx.rank(w)==rank(truth[w],P);counts['updates']+=1
    x=rng.randrange(len(truth));assert idx.pair(w,x)==brute_pair(truth[w],truth[x],P);counts['pairs']+=1
    assert idx.rank_after(w,[(0,j,-d)])==rank(apply(truth[w],[(0,j,-d)],P),P);counts['rank_after']+=1
    b={0:1};ell={j:1};assert idx.force(w,b,ell)==brute_force(truth[w],b,ell,P);counts['force']+=1
counts['switches']+=idx.switches;counts['nontrivial_detours']+=idx.detours
# Algebraic exponent certificate (exact rational arithmetic).
a,b=F(50324,100000),F(80668,100000)
def rho(x,y,z):
    x,y,z=sorted((F(x),F(y),F(z)),reverse=True)
    return x+y+max(F(0),(x+y)*z-x*y)**2/(4*x*y*z)
exponents=[a+b,rho(1,a,b)-a,rho(1,1,b)-b]
assert max(exponents)<=F(8187,6250)
print('Exact exponent inequalities:', [str(x) for x in exponents]);print('Decimal exponents:',[float(x) for x in exponents])
for k,v in counts.items():print(k+':',v)
print('PASS: dense semantic backend, sparse adapter, rank and query identities, branching, detour, exact exponent certificate')
