"""Small exact reference for the finite reductions. Not the fast upstream engine.
Python 3, standard library only. Matrix factors in the CRT route are over F_p.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod, lcm
from dataclasses import dataclass

@dataclass
class Edge:
    u: int
    v: int
    a: list

@dataclass
class Core:
    w: dict
    es: list
    scalar: int
    denominator: int
    bound: int
    log: list

def tr(a):
    return [list(x) for x in zip(*a)]

def oriented(e, u):
    return e.a if e.u == u else tr(e.a)

def other(e, u):
    return e.v if e.u == u else e.u

def brute(w, es):
    vs = list(w)
    total = F(0)
    for values in product(*(range(len(w[v])) for v in vs)):
        x = dict(zip(vs, values))
        total += prod(F(w[v][x[v]]) for v in vs) * prod(
            F(e.a[x[e.u]][x[e.v]]) for e in es)
    return total

def scale(values):
    a = [F(x) for x in values]
    d = lcm(*(x.denominator for x in a))
    return [int(x*d) for x in a], d

def clear(w, es):
    W, E, D = {}, [], 1
    for v, a in w.items():
        W[v], d = scale(a); D *= d
    for e in es:
        vals, d = scale([x for row in e.a for x in row]); D *= d
        q = len(e.a[0]); E.append(Edge(e.u,e.v,[vals[i:i+q] for i in range(0,len(vals),q)]))
    bound = prod(len(a)*max(1,max(map(abs,a))) for a in W.values())
    bound *= prod(max(1,max(abs(x) for row in e.a for x in row)) for e in E)
    return W,E,D,bound

def rank_one(a):
    """Return integral outer factors, or None if rank > 1; zero handled outside."""
    i,j = next((i,j) for i,row in enumerate(a) for j,x in enumerate(row) if x)
    col = [row[j] for row in a]
    g = gcd(*col)
    u = [x//g for x in col]
    if any(x % u[i] for x in a[i]): return None
    v = [x//u[i] for x in a[i]]
    return (u,v) if all(a[k][l]==x*y for k,x in enumerate(u) for l,y in enumerate(v)) else None

def core(w, es):
    W,E,D,bd = clear(w,es)
    a, log = 1, []
    while True:
        if not a or any(not any(x) for x in W.values()) or any(not any(x for row in e.a for x in row) for e in E):
            return Core({},[],0,D,bd,log)
        hit = False
        for k,e in enumerate(E):
            f = rank_one(e.a)
            if f is not None:
                u,v=f
                W[e.u]=[x*y for x,y in zip(W[e.u],u)]
                W[e.v]=[x*y for x,y in zip(W[e.v],v)]
                E.pop(k); log.append(('rank1',e.u,e.v)); hit=True; break
        if hit: continue
        for v in list(W):
            inc=[k for k,e in enumerate(E) if v in (e.u,e.v)]
            if len(inc)>2: continue
            z=W[v]; local=[E[k] for k in inc]
            nbr=[other(e,v) for e in local]
            # Record enough for exact reverse conditional reconstruction.
            log.append(('vertex',v,z[:],[(u,oriented(e,u)) for u,e in zip(nbr,local)]))
            if not inc: a*=sum(z)
            elif len(inc)==1:
                u=nbr[0]; A=oriented(local[0],u)
                W[u]=[W[u][i]*sum(x*y for x,y in zip(row,z)) for i,row in enumerate(A)]
            else:
                u,t=nbr; A=oriented(local[0],u); B=oriented(local[1],v)
                if u==t:
                    W[u]=[W[u][i]*sum(A[i][j]*z[j]*B[j][i] for j in range(len(z))) for i in range(len(W[u]))]
                else:
                    C=[[sum(A[i][j]*z[j]*B[j][k] for j in range(len(z))) for k in range(len(W[t]))] for i in range(len(W[u]))]
            for k in reversed(inc): E.pop(k)
            if len(inc)==2 and nbr[0]!=nbr[1]: E.append(Edge(nbr[0],nbr[1],C))
            del W[v]; hit=True; break
        if not hit: return Core(W,E,a,D,bd,log)

def rank_parts(a,p=None):
    """Outer-product elimination over Q or F_p; returns columns, rows."""
    red=(lambda x:F(x)) if p is None else (lambda x:x%p)
    m=[[red(x) for x in row] for row in a]; U,V=[],[]
    while True:
        pivot=next(((i,j) for i,row in enumerate(m) for j,x in enumerate(row) if x),None)
        if pivot is None:return U,V
        i,j=pivot
        c=[row[j] for row in m]
        inv=1/m[i][j] if p is None else pow(m[i][j],-1,p)
        d=[red(x*inv) for x in m[i]]
        U.append(c);V.append(d)
        m=[[red(x-c[k]*d[l]) for l,x in enumerate(row)] for k,row in enumerate(m)]

def rank_sum(w,es,p=None,pad=None):
    """Exhaustive Boolean rank-label contraction with invalid-code zeroing."""
    red=(lambda x:x) if p is None else (lambda x:x%p)
    parts=[rank_parts(e.a,p) for e in es]
    if pad is None:pad=[len(rank_parts(e.a)[0]) for e in es]
    if any(r==0 for r in pad): return 0
    bits=[(r-1).bit_length() for r in pad]
    inc={v:[] for v in w}
    for k,e in enumerate(es):inc[e.u].append((k,0));inc[e.v].append((k,1))
    total=0
    for labels in product(*(range(1<<b) for b in bits)):
        if any(j>=r or j>=len(parts[k][0]) for k,(j,r) in enumerate(zip(labels,pad))):continue
        term=1
        for v,weights in w.items():
            value=sum(weights[x]*prod(parts[k][side][labels[k]][x] for k,side in inc[v]) for x in range(len(weights)))
            term=red(term*red(value))
        total=red(total+term)
    return total

def branch(w,es,heavy):
    for vals in product(*(range(len(w[v])) for v in heavy)):
        fixed=dict(zip(heavy,vals)); W={v:list(a) for v,a in w.items() if v not in fixed}; E=[];a=1
        for v,x in fixed.items(): a*=w[v][x]
        for e in es:
            if e.u in fixed and e.v in fixed:a*=e.a[fixed[e.u]][fixed[e.v]]
            elif e.u in fixed:W[e.v]=[x*y for x,y in zip(W[e.v],e.a[fixed[e.u]])]
            elif e.v in fixed:W[e.u]=[x*row[fixed[e.v]] for x,row in zip(W[e.u],e.a)]
            else:E.append(e)
        yield W,E,a

def primes():
    ps=[];n=2
    while True:
        if all(n%p for p in ps if p*p<=n):ps.append(n);yield n
        n+=1

def crt(residues):
    z,m=0,1
    for p,r in residues:
        z+=m*((r-z)*pow(m,-1,p)%p);m*=p
    return z-m if 2*z>m else z

def solve(w,es,force_threshold=None):
    c=core(w,es)
    if not c.es:return F(c.scalar,c.denominator)
    bs=[(len(rank_parts(e.a)[0])-1).bit_length() for e in c.es];s=sum(bs)
    # For test purposes use an integer ceiling computed without floating point.
    limit=next(k for k in range(1,s+1) if k**10>=s**9) if force_threshold is None else force_threshold
    d={v:0 for v in c.w}
    for e,b in zip(c.es,bs):d[e.u]+=b;d[e.v]+=b
    heavy=[v for v in d if d[v]>limit]
    residues=[];m=1
    for p in primes():
        r=sum(a*rank_sum(W,E,p) for W,E,a in branch(c.w,c.es,heavy))*c.scalar%p
        residues.append((p,r));m*=p
        if m>2*c.bound:break
    return F(crt(residues),c.denominator)

def tensor_direct(edges,vertices,tables):
    return sum(prod(tables[v][tuple(bits[k] for k,e in enumerate(edges) if v in e)] for v in vertices)
               for bits in product((0,1),repeat=len(edges)))

def tensor_grouped(edges,vertices,tables,group,K):
    """Exact padded clique identity for an arbitrary grouping, exhaustive backend."""
    pairs=[(i,j) for i in range(K) for j in range(i+1,K)]
    crossing={ij:[] for ij in pairs};inside={i:[] for i in range(K)}
    for k,(u,v) in enumerate(edges):
        i,j=group[u],group[v]
        if i==j:inside[i].append(k)
        else:crossing[tuple(sorted((i,j)))].append(k)
    lam=max(1,max(map(len,crossing.values()),default=0))
    ans=0
    for codes in product(range(1<<lam),repeat=len(pairs)):
        if any(code>>len(crossing[ij]) for ij,code in zip(pairs,codes)):continue
        ext={k:(code>>b)&1 for ij,code in zip(pairs,codes) for b,k in enumerate(crossing[ij])}
        term=1
        for i in range(K):
            groupval=0
            for local in product((0,1),repeat=len(inside[i])):
                x=ext|dict(zip(inside[i],local))
                groupval+=prod(tables[v][tuple(x[k] for k,e in enumerate(edges) if v in e)] for v in vertices if group[v]==i)
            term*=groupval
        ans+=term
    return ans
