#!/usr/bin/env python3
"""Exact reference checks. The core backend is exhaustive, not the fast theorem."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
import json, random, math

@dataclass(frozen=True)
class Edge:
    u: int
    v: int
    t: int
    s: int
    w: tuple


def compositions(n,q):
    if q==1:
        yield (n,); return
    for i in range(n+1):
        for tail in compositions(n-i,q-1): yield (i,)+tail


def histkeys(types,q,t):
    return [sum(p,()) for p in product(*(tuple(compositions(types.count(j),q)) for j in range(t)))]


def unit(t,a,q,k):
    return tuple(int(i==t*q+a) for i in range(q*k))


def add(a,b): return tuple(x+y for x,y in zip(a,b))


def conv(a,b):
    ans=defaultdict(F)
    for h,x in a.items():
        for g,y in b.items(): ans[add(h,g)]+=x*y
    return dict(ans)


def incident(v,edges):
    return [t for e in edges for x,t in ((e.u,e.t),(e.v,e.s)) if x==v]


def brute(vs,es,tab,q,t):
    z=F(0); zero=(0,)*(q*t)
    for assn in product(range(q),repeat=2*len(es)):
        h={v:zero for v in vs}; val=F(1)
        for i,e in enumerate(es):
            a,b=assn[2*i:2*i+2];val*=e.w[a][b]
            if not val: break
            h[e.u]=add(h[e.u],unit(e.t,a,q,t));h[e.v]=add(h[e.v],unit(e.s,b,q,t))
        if val:
            for v in vs: val*=tab[v].get(h[v],0)
            z+=val
    return z


def rank_one(es,vs,tab,q,t):
    """Remove rank-one original edges, marginalizing their independent ports."""
    retained=[]; dropped=defaultdict(list); zero=(0,)*(q*t)
    for e in es:
        pivot=next(((a,b) for a in range(q) for b in range(q) if e.w[a][b]),None)
        if pivot is None: return None,None
        a,b=pivot;p=e.w[a][b]
        if all(e.w[i][j]*p==e.w[i][b]*e.w[a][j] for i in range(q) for j in range(q)):
            dropped[e.u].append((e.t,tuple(e.w[i][b] for i in range(q))))
            dropped[e.v].append((e.s,tuple(F(e.w[a][j],p) for j in range(q))))
        else:retained.append(e)
    out={}
    for v in vs:
        d={zero:F(1)}
        for ty,w in dropped[v]:d=conv(d,{unit(ty,a,q,t):w[a] for a in range(q)})
        out[v]={h:sum((x*tab[v].get(add(h,g),0) for g,x in d.items()),F(0)) for h in histkeys(incident(v,retained),q,t)}
    return retained,out


def blocks(vs,es):
    """Tarjan edge-stack algorithm for loopless multigraphs."""
    adj={v:[] for v in vs}
    for i,e in enumerate(es):adj[e.u].append((e.v,i));adj[e.v].append((e.u,i))
    disc={};low={};stack=[];out=[];clock=0
    def dfs(v,pe):
        nonlocal clock
        clock+=1;disc[v]=low[v]=clock
        for u,i in adj[v]:
            if i==pe:continue
            if u not in disc:
                stack.append(i);dfs(u,i);low[v]=min(low[v],low[u])
                if low[u]>=disc[v]:
                    b=[]
                    while True:
                        k=stack.pop();b.append(es[k])
                        if k==i:break
                    out.append(b)
            elif disc[u]<disc[v]:stack.append(i);low[v]=min(low[v],disc[u])
    for v in vs:
        if v not in disc:dfs(v,-1);assert not stack
    assert sum(map(len,out))==len(es)
    return out


def core_contract(vs,es,tab,q,t):
    """Eliminate degree-two paths; use brute force only on residual core."""
    vs=set(vs);es=list(es);tab=dict(tab)
    while True:
        changed=False
        for v in list(vs):
            ids=[i for i,e in enumerate(es) if e.u==v or e.v==v]
            if len(ids)!=2 or any(es[i].u==es[i].v for i in ids):continue
            i,j=ids;e,f=es[i],es[j]
            def towards(e):
                if e.v==v:return e.u,e.t,e.s,e.w
                return e.v,e.s,e.t,tuple(zip(*e.w))
            u,ut,vt,A=towards(e);w,wt,vs2,B=towards(f)
            M=tuple(tuple(sum((A[x][a]*tab[v].get(add(unit(vt,a,q,t),unit(vs2,b,q,t)),0)*B[y][b] for a in range(q) for b in range(q)),F(0)) for y in range(q)) for x in range(q))
            es=[e for k,e in enumerate(es) if k not in (i,j)]+[Edge(u,w,ut,wt,M)]
            vs.remove(v);del tab[v];changed=True;break
        if not changed:break
    return brute(sorted(vs),es,tab,q,t),len(es)


def solve(vs,es,tab,q,t,stats):
    es,tab=rank_one(es,vs,tab,q,t)
    if es is None:return F(0)
    bs=blocks(vs,es);bv=[sorted({x for e in b for x in (e.u,e.v)}) for b in bs]
    adj={v:[] for v in vs}
    for i,b in enumerate(bv):
        for v in b:adj[v].append(i)
    zero=(0,)*(q*t);visited=set()
    def vertex(v,p):
        visited.add(v);D={zero:F(1)}
        for i in adj[v]:
            if i!=p:D=conv(D,block(i,v))
        ty=[] if p is None else incident(v,bs[p])
        return {h:sum((x*tab[v].get(add(h,g),0) for g,x in D.items()),F(0)) for h in histkeys(ty,q,t)}
    def block(i,r):
        B=bs[i];V=bv[i];local={v:vertex(v,i) for v in V if v!=r}
        ans={};beta=len(B)-len(V)+1
        stats['max_beta']=max(stats['max_beta'],beta)
        for h in histkeys(incident(r,B),q,t):
            local[r]={h:1}
            a,k=core_contract(V,B,local,q,t)
            if beta>=2:assert k<=3*(beta-1) or k==1,(beta,k)
            stats['core_calls']+=1;ans[h]=a
        return ans
    z=F(1)
    for v in vs:
        if v not in visited:z*=vertex(v,None)[zero]
    return z


class Circuit:
    def __init__(self,d):self.d=d;self.g=[]
    def gate(self,fn,*args):
        i=self.d+2+len(self.g);self.g.append((fn,args));return i
    def evaluate(self,bits,out):
        v=list(bits)+[0,1]
        for fn,args in self.g:v.append(fn(*(v[i] for i in args)))
        return tuple(v[i] for i in out)


def counter(d):
    """Balanced binary adders, little-endian outputs; explicit gate count."""
    C=Circuit(d);z=d;w=[(i,) for i in range(d)]
    if not w:return C,(z,)
    while len(w)>1:
        if len(w)%2:w.append((z,))
        nxt=[]
        for A,B in zip(w[::2],w[1::2]):
            k=max(len(A),len(B));carry=z;out=[]
            for j in range(k):
                a=A[j] if j<len(A) else z;b=B[j] if j<len(B) else z
                s=C.gate(lambda x,y:x^y,a,b);out.append(C.gate(lambda x,y:x^y,s,carry))
                u=C.gate(lambda x,y:x&y,a,b);v=C.gate(lambda x,y:x&y,s,carry);carry=C.gate(lambda x,y:x|y,u,v)
            nxt.append(tuple(out)+(carry,))
        w=nxt
    return C,w[0]


def example_spin(q,t,n,edges,rng):
    # Half-edge alphabet is (own spin, neighbor spin).
    a=q*q;W=tuple(tuple(int(x//q==y%q and x%q==y//q) for y in range(a)) for x in range(a))
    es=[Edge(u,v,0,0,W) for u,v in edges];vs=list(range(n));tables={};rules={}
    for v in vs:
        d=len(incident(v,es));rules[v]={(x,h):rng.randint(0,1) for x in range(q) for h in compositions(d,q)}
        tables[v]={}
        for h in histkeys([0]*d,a,1):
            if d==0:val=sum(rules[v][x,(0,)*q] for x in range(q))
            else:
                own=[sum(h[x*q:(x+1)*q]) for x in range(q)]
                x=next((x for x in range(q) if own[x]==d),None)
                val=0 if x is None else rules[v][x,tuple(h[x*q+y] for y in range(q))]
            tables[v][h]=val
    z=0
    for x in product(range(q),repeat=n):
        val=1
        for v in vs:
            neigh=[b if a==v else a for a,b in edges if v in (a,b)]
            h=tuple(sum(x[u]==j for u in neigh) for j in range(q));val*=rules[v][x[v],h]
        z+=val
    assert solve(vs,es,tables,a,1,{'max_beta':0,'core_calls':0})==z


def main():
    rng=random.Random(2601202); stats={'max_beta':0,'core_calls':0};cases=0
    # All simple graph topologies on four vertices (binary signed weights).
    all_edges=[(i,j) for i in range(4) for j in range(i+1,4)]
    for mask in range(1<<len(all_edges)):
        vs=list(range(4));q=2;t=2;es=[]
        for k,(u,v) in enumerate(all_edges):
            if not (mask>>k)&1:continue
            if rng.randrange(3)==0:
                a=[rng.randint(-2,2) for _ in range(q)];b=[rng.randint(-2,2) for _ in range(q)];W=tuple(tuple(x*y for y in b) for x in a)
            else:W=tuple(tuple(rng.randint(-2,3) for _ in range(q)) for _ in range(q))
            es.append(Edge(u,v,rng.randrange(t),rng.randrange(t),W))
        tab={v:{h:F(rng.randint(-3,4),rng.randint(1,4)) for h in histkeys(incident(v,es),q,t)} for v in vs}
        assert solve(vs,es,tab,q,t,stats)==brute(vs,es,tab,q,t),(mask,es);cases+=1
    # Ternary labels; repeated articulation; all-rank-one and zero factors.
    for k in range(18):
        q=3;t=2;vs=list(range(5));pairs=[(0,1),(1,2),(2,0),(0,3),(0,4)][:4]
        es=[Edge(u,v,rng.randrange(t),rng.randrange(t),tuple(tuple(rng.randrange(-1,3) for _ in range(q)) for _ in range(q))) for u,v in pairs]
        tab={v:{h:F(rng.randrange(-2,3),rng.randrange(1,4)) for h in histkeys(incident(v,es),q,t)} for v in vs}
        assert solve(vs,es,tab,q,t,stats)==brute(vs,es,tab,q,t);cases+=1
    # Explicit two triangles sharing a vertex, and a theta graph with parallel paths.
    for pairs in [[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)],[(0,1),(1,2),(2,0),(0,3),(3,2)],[(0,1),(0,1),(0,1)]]:
        vs=list(range(5));q=2;t=1;es=[Edge(u,v,0,0,((1,2),(3,4))) for u,v in pairs]
        tab={v:{h:rng.randrange(-3,4) for h in histkeys(incident(v,es),q,t)} for v in vs}
        assert solve(vs,es,tab,q,t,stats)==brute(vs,es,tab,q,t);cases+=1
    # Force a genuinely branching core with cycle rank three (K4).
    vs=list(range(4));q=2;t=2
    es=[Edge(u,v,(u+v)%2,v%2,((1,2),(3,5))) for u,v in all_edges]
    tab={v:{h:F(rng.randrange(-2,5),rng.randrange(1,4)) for h in histkeys(incident(v,es),q,t)} for v in vs}
    assert solve(vs,es,tab,q,t,stats)==brute(vs,es,tab,q,t);cases+=1
    # Dense rank-one graph: independent local sums give a separate exact oracle.
    q=2;t=2;vs=list(range(9));es=[];unaries=defaultdict(list)
    for u in vs:
        for v in vs[u+1:]:
            ty,sy=rng.randrange(t),rng.randrange(t);a=(rng.randrange(1,5),rng.randrange(1,5));c=(rng.randrange(1,5),rng.randrange(1,5))
            es.append(Edge(u,v,ty,sy,tuple(tuple(x*y for y in c) for x in a)))
            unaries[u].append((ty,a));unaries[v].append((sy,c))
    tab={v:{h:F(rng.randrange(1,7),rng.randrange(1,5)) for h in histkeys(incident(v,es),q,t)} for v in vs}
    want=F(1)
    for v in vs:
        local=F(0)
        for labels in product(range(q),repeat=len(unaries[v])):
            h=(0,)*(q*t);w=F(1)
            for (ty,a),x in zip(unaries[v],labels):h=add(h,unit(ty,x,q,t));w*=a[x]
            local+=w*tab[v][h]
        want*=local
    dense_stats={'max_beta':0,'core_calls':0};assert solve(vs,es,tab,q,t,dense_stats)==want
    assert dense_stats['core_calls']==0
    # A windmill with 30 cyclic blocks and a high-degree articulation.
    # Independent closed form: leaf-edge sums times a binomial center sum.
    k=30;q=2;t=1;vs=list(range(2*k+1));W=((1,2),(3,5));es=[]
    for i in range(k):
        a,b=2*i+1,2*i+2
        es.extend([Edge(0,a,0,0,W),Edge(0,b,0,0,W),Edge(a,b,0,0,W)])
    tab={v:{h:1 for h in histkeys(incident(v,es),q,t)} for v in vs}
    tab[0]={h:F((h[1]%7)+1,h[1]+1) for h in histkeys(incident(0,es),q,t)}
    r0,r1=map(sum,W);S=sum(map(sum,W))
    want=S**k*sum((math.comb(2*k,j)*r0**(2*k-j)*r1**j*tab[0][(2*k-j,j)] for j in range(2*k+1)),F(0))
    wind_stats={'max_beta':0,'core_calls':0};assert solve(vs,es,tab,q,t,wind_stats)==want;assert wind_stats['max_beta']==1
    # A zero edge factor annihilates even signed vertex weights.
    zedge=[Edge(0,1,0,0,((0,0),(0,0)))];ztab={v:{h:-1 for h in histkeys([0],2,1)} for v in [0,1]}
    assert solve([0,1],zedge,ztab,2,1,stats)==0
    # Compare exact graph-spin encoding to enumeration of vertex states.
    for pairs in [[],[(0,1)],[(0,1),(1,2),(2,0)],[(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)],[(0,1),(0,2),(0,3),(0,4)]]:
        for _ in range(4):example_spin(2,1,5,pairs,rng)
    gates=0;assignments=0;max_ratio=0
    for d in range(1,13):
        C,out=counter(d);gates+=len(C.g);max_ratio=max(max_ratio,len(C.g)/d)
        for bits in product((0,1),repeat=d):
            assert sum(x<<i for i,x in enumerate(C.evaluate(bits,out)))==sum(bits);assignments+=1
    for d in [31,32,33,63,64,65,255,256,257,1024]:
        C,out=counter(d);max_ratio=max(max_ratio,len(C.g)/d)
        for _ in range(20):
            bits=[rng.randrange(2) for _ in range(d)];assert sum(x<<i for i,x in enumerate(C.evaluate(bits,out)))==sum(bits);assignments+=1
    print(json.dumps({'status':'PASS','reference_graph_cases':cases,'spin_encoding_cases':20,'counter_assignments':assignments,'max_counter_gates_per_input':max_ratio,'block_statistics':stats,'additional_closed_form_cases':3,'windmill':{'blocks':30,'total_cycle_rank':30,'max_block_cycle_rank':wind_stats['max_beta'],'articulation_degree':60},'dense_rank_one_graph':{'vertices':9,'original_edges':36,'residual_block_calls':dense_stats['core_calls']},'seed':2601202,'backend':'exhaustive residual core; fast upstream theorem not implemented'},indent=2))

if __name__=='__main__':main()
