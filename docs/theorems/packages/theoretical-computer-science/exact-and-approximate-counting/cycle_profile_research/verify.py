#!/usr/bin/env python3
"""Exact finite checks of the new reductions; no imported fast backend.

The block evaluator enumerates local edge statuses instead of contracting the
compressed tensors. It implements the signed cycle-space expansion and
articulation messages, and the interpolation/completion pipeline is exact.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, comb
import random


def cycle_count(p):
    seen=set(); c=0
    for v in range(len(p)):
        if v not in seen:
            c+=1
            while v not in seen:
                seen.add(v); v=p[v]
    return c


def matrix(S,U,V):
    return [[S[i][j]+sum(a*b for a,b in zip(U[i],V[j])) for j in range(len(S))] for i in range(len(S))]


def brute_profile(A):
    n=len(A); out=[0]*(n+1)
    for p in permutations(range(n)):
        w=1
        for i,j in enumerate(p): w*=A[i][j]
        out[cycle_count(p)]+=w
    return out


def peval(coeff,t):
    v=0
    for c in reversed(coeff): v=v*t+c
    return v


def partials(S):
    n=len(S); p=[-1]*n
    def rec(i,used,w):
        if i==n:
            yield tuple(p),w; return
        p[i]=-1
        yield from rec(i+1,used,w)
        for j,v in enumerate(S[i]):
            if v and j not in used:
                p[i]=j
                yield from rec(i+1,used|{j},w*v)
        p[i]=-1
    yield from rec(0,set(),1)


def pieces(p):
    incoming={v for v in p if v>=0}; seen=set(); paths=[]; cycles=[]
    for v in range(len(p)):
        if v not in incoming:
            path=[]; u=v
            while u>=0:
                path.append(u); seen.add(u); u=p[u]
            paths.append(path)
    for v in range(len(p)):
        if v not in seen:
            cyc=[]; u=v
            while u not in seen:
                cyc.append(u); seen.add(u); u=p[u]
            cycles.append(cyc)
    return paths,cycles


def direct_Q(S,U,V,X,t,z=None):
    r=len(X); out=0
    for p,w in partials(S):
        paths,cycles=pieces(p)
        for C in cycles: w*=t if z is None or len(C)<=2 else z
        for P in paths:
            s,e=P[0],P[-1]
            w*=sum(V[s][a]*X[a][b]*U[e][b] for a in range(r) for b in range(r))
        out+=w
    return out


def graph_edges(S):
    return [(i,j) for i in range(len(S)) for j in range(i+1,len(S)) if S[i][j] or S[j][i]]


def blocks(n,edges):
    """Tarjan edge blocks, including bridges. Isolates handled separately."""
    adj=[[] for _ in range(n)]
    for k,(u,v) in enumerate(edges): adj[u].append((v,k)); adj[v].append((u,k))
    tin=[-1]*n; low=[0]*n; stack=[]; out=[]; time=0
    def visit(v,parent):
        nonlocal time
        tin[v]=low[v]=time; time+=1
        for u,k in adj[v]:
            if k==parent: continue
            if tin[u]<0:
                stack.append(k); visit(u,k); low[v]=min(low[v],low[u])
                if low[u]>=tin[v]:
                    B=[]
                    while True:
                        e=stack.pop(); B.append(edges[e])
                        if e==k: break
                    out.append(tuple(sorted(B)))
            elif tin[u]<tin[v]:
                stack.append(k); low[v]=min(low[v],tin[u])
    for v in range(n):
        if tin[v]<0: visit(v,-1)
    assert not stack
    assert sorted(e for B in out for e in B)==sorted(edges)
    return out


def cycle_packs(B):
    """All degree-0/2 subgraphs via free feedback bits and leaf parity."""
    vs=sorted({v for e in B for v in e}); adj={v:[] for v in vs}; non=[]
    par={v:v for v in vs}
    def root(v):
        while par[v]!=v: v=par[v]
        return v
    for e in B:
        u,v=e; a,b=root(u),root(v)
        if a==b: non.append(e)
        else: par[a]=b; adj[u].append((v,e)); adj[v].append((u,e))
    order=[]; parent={}
    for v in vs:
        if v in parent: continue
        parent[v]=(None,None); todo=[v]
        while todo:
            x=todo.pop(); order.append(x)
            for y,e in adj[x]:
                if y not in parent: parent[y]=(x,e); todo.append(y)
    for mask in range(1<<len(non)):
        chosen={e for k,e in enumerate(non) if (mask>>k)&1}; parity={v:0 for v in vs}
        for u,v in chosen: parity[u]^=1; parity[v]^=1
        for v in reversed(order):
            u,e=parent[v]
            if u is not None and parity[v]: chosen.add(e); parity[u]^=1
            if u is None: assert parity[v]==0
        g={v:[] for v in vs}
        for u,v in chosen: g[u].append(v); g[v].append(u)
        if any(len(g[v]) not in (0,2) for v in vs): continue
        seen=set(); c=0
        for v in vs:
            if g[v] and v not in seen:
                c+=1; todo=[v]; seen.add(v)
                while todo:
                    for u in g[todo.pop()]:
                        if u not in seen: seen.add(u); todo.append(u)
        yield frozenset(chosen),c


def local_sum(B, G, S, palette, t, mode, marked=frozenset()):
    """Enumerate uncolored bond statuses, then sum constant component colors.
    G[v](a,p,q) includes vertex/child factors. p=in, q=out.
    mode='profile': short cycles weight t, canonical color 0.
    mode='colored': ordinary monochromatic selected arcs (no short correction).
    """
    vs=sorted(G); out=0
    choices=[]
    for u,v in B:
        opts=[] if (u,v) in marked else [(0,0,1,False)]
        if S[u][v]: opts.append((1,0,S[u][v],(u,v) in marked))
        if S[v][u]: opts.append((0,1,S[v][u],(u,v) in marked))
        if (u,v) not in marked and S[u][v] and S[v][u]:
            opts.append((1,1,S[u][v]*S[v][u]*(t if mode=='profile' else 1),mode=='profile'))
        choices.append(opts)
    for states in product(*choices):
        ins={v:0 for v in vs}; outs=ins.copy(); adj={v:[] for v in vs}; fixed=set(); w=1
        for (u,v),(uv,vu,a,force) in zip(B,states):
            ins[v]+=uv; outs[u]+=uv; ins[u]+=vu; outs[v]+=vu; w*=a
            if uv or vu: adj[u].append(v); adj[v].append(u)
            if force: fixed.update((u,v))
        if max(ins.values(),default=0)>1 or max(outs.values(),default=0)>1 or not w: continue
        seen=set()
        for v in vs:
            if v in seen: continue
            comp=[]; todo=[v]; seen.add(v)
            while todo:
                x=todo.pop(); comp.append(x)
                for y in adj[x]:
                    if y not in seen: seen.add(y); todo.append(y)
            val=0
            for a in ([0] if any(x in fixed for x in comp) else range(palette)):
                vv=1
                for x in comp: vv*=G[x][a,ins[x],outs[x]]
                val+=vv
            w*=val
        out+=w
    return out


def block_partition(S, base, palette, t, mode, correction=None):
    n=len(S); Bs=blocks(n,graph_edges(S)); adj=[[] for _ in range(n)]
    for k,B in enumerate(Bs):
        for v in {v for e in B for v in e}: adj[v].append(k)
    seen=set()
    states=list(product(range(palette),range(2),range(2)))
    def vertex(v,parent):
        seen.add(v)
        conv={(a,p,q):int(p==q==0) for a,p,q in states}
        for b in adj[v]:
            if b==parent: continue
            msg=block(b,v)
            conv={(a,p,q):sum(conv[a,i,j]*msg[a,p-i,q-j] for i in range(p+1) for j in range(q+1)) for a,p,q in states}
        return {(a,p,q):sum(conv[a,i,j]*base[v][a,p+i,q+j] for i in range(2-p) for j in range(2-q)) for a,p,q in states}
    def block(k,parent):
        B=Bs[k]; vs={v for e in B for v in e}
        G={v:vertex(v,k) for v in vs if v!=parent}
        packs=list(cycle_packs(B)) if correction is not None else [(frozenset(),0)]
        msg={}
        for s in states:
            G[parent]={z:int(z==s) for z in states}
            msg[s]=sum((correction**c if correction is not None else 1)*local_sum(B,G,S,palette,t,mode,M) for M,c in packs)
        return msg
    ans=1
    for v in range(n):
        if v not in seen:
            G=vertex(v,-1); ans*=sum(G[a,0,0] for a in range(palette))
    return ans


def block_Q(S,U,V,X,t,z=None):
    r=len(X); palette=r if z is None else z
    assert palette>=r>0
    base=[]
    for i in range(len(S)):
        W=[sum(X[a][b]*U[i][b] for b in range(r)) for a in range(r)]
        d={}
        for a,p,q in product(range(palette),range(2),range(2)):
            if a<r:
                val=(1 if p else V[i][a])*(1 if q else W[a])
            else: val=int(p==q==1) # extra colors cannot end a path
            if a==0 and p==q==0: val+=t*S[i][i]
            d[a,p,q]=val
        base.append(d)
    return block_partition(S,base,palette,t,'profile',t-r if z is None else None)


def colored_block(S,U,V,q,x,y):
    r=len(U[0]); base=[]
    for i in range(len(S)):
        d={}
        for c,p,s in product(range(q),range(2),range(2)):
            val=(1 if p else sum(V[i][a]*y[c*r+a] for a in range(r)))*(1 if s else sum(U[i][a]*x[c*r+a] for a in range(r)))
            if p==s==0: val+=S[i][i]
            d[c,p,s]=val
        base.append(d)
    return block_partition(S,base,q,1,'colored')


def direct_colored(S,U,V,q,x,y):
    r=len(U[0]); out=0
    for p,w in partials(S):
        paths,cycles=pieces(p); w*=q**len(cycles)
        for P in paths:
            s,e=P[0],P[-1]
            w*=sum(sum(V[s][a]*y[c*r+a] for a in range(r))*sum(U[e][a]*x[c*r+a] for a in range(r)) for c in range(q))
        out+=w
    return out


def simplex(n,d):
    if d==0: yield (); return
    for a in range(n+1):
        for rest in simplex(n-a,d-1): yield (a,)+rest


def poly_mul(A,B,n):
    C=defaultdict(F)
    for a,u in A.items():
        for b,v in B.items():
            c=tuple(x+y for x,y in zip(a,b))
            if sum(c)<=n: C[c]+=u*v
    return {a:v for a,v in C.items() if v}


def binom_poly(a):
    p=[F(1)]
    for k in range(a):
        q=[F(0)]*(len(p)+1)
        for i,c in enumerate(p): q[i]-=k*c/(k+1); q[i+1]+=c/(k+1)
        p=q
    return p


def recover_simplex(values,n,d):
    """Newton differences followed by monomial expansion."""
    out=defaultdict(F); bc=[binom_poly(i) for i in range(n+1)]
    for a in simplex(n,d):
        delta=0
        for b in product(*(range(i+1) for i in a)):
            c=(-1)**(sum(a)-sum(b))
            for i,j in zip(a,b): c*=comb(i,j)
            delta+=c*values[b]
        if not delta: continue
        for e in product(*(range(i+1) for i in a)):
            c=F(delta)
            for i,j in zip(a,e): c*=bc[i][j]
            out[e]+=c
    return {e:c for e,c in out.items() if c}


def exp_traces(r,n,t):
    """Truncated exp(t sum tr(X^k)/k), independently computed via walks."""
    d=r*r; zero=(0,)*d; H=defaultdict(F)
    for k in range(1,n+1):
        for walk in product(range(r),repeat=k):
            e=[0]*d
            for a,b in zip(walk,walk[1:]+walk[:1]): e[a*r+b]+=1
            H[tuple(e)]+=F(t,k)
    res=defaultdict(F,{zero:F(1)}); power={zero:F(1)}
    for j in range(1,n+1):
        power=poly_mul(power,H,n)
        for m,v in power.items(): res[m]+=v/factorial(j)
    return res


def completion_direct(m,r,t):
    types=[(i//r,i%r) for i,k in enumerate(m) for _ in range(k)]; out=0
    for p in permutations(range(len(types))):
        if all(types[i][1]==types[j][0] for i,j in enumerate(p)): out+=t**cycle_count(p)
    return out


def prod_fact(m):
    v=1
    for x in m: v*=factorial(x)
    return v


def full_pipeline(S,U,V):
    n=len(S); r=len(U[0]); vals={}
    for t in range(n+1):
        grid={a:block_Q(S,U,V,[a[i*r:(i+1)*r] for i in range(r)],t) for a in simplex(n,r*r)}
        coeff=recover_simplex(grid,n,r*r); dense=exp_traces(r,n,t)
        vals[(t,)]=sum(c*prod_fact(m)*dense.get(m,0) for m,c in coeff.items())
    out=recover_simplex(vals,n,1)
    return [out.get((i,),0) for i in range(n+1)]


def fixed_pipeline(S,U,V,q):
    n=len(S); d=q*len(U[0]); grid={a:colored_block(S,U,V,q,a[:d],a[d:]) for a in simplex(2*n,2*d)}
    coeff=recover_simplex(grid,2*n,2*d)
    return sum(c*prod_fact(a[:d]) for a,c in coeff.items() if a[:d]==a[d:])


def rand_data(rng,n,r,support):
    S=[[0]*n for _ in range(n)]
    for i,j in support:
        S[i][j]=rng.choice([-2,-1,0,1,2]); S[j][i]=rng.choice([-2,-1,0,1,2])
        if S[i][j]==S[j][i]==0: S[i][j]=1
    for i in range(n): S[i][i]=rng.choice([-2,0,0,1])
    U=[[rng.choice([-2,-1,0,1,2]) for _ in range(r)] for _ in range(n)]
    V=[[rng.choice([-2,-1,0,1,2]) for _ in range(r)] for _ in range(n)]
    return S,U,V


def run():
    rng=random.Random(20261202)
    cnt=defaultdict(int)
    # Verify cycle-space enumeration independently on all 4-vertex graphs.
    all_edges=[(i,j) for i in range(4) for j in range(i+1,4)]
    for bits in range(1<<len(all_edges)):
        E=tuple(e for i,e in enumerate(all_edges) if bits>>i&1)
        actual={s for s,k in cycle_packs(E)}; expected=set()
        for m in range(1<<len(E)):
            C=frozenset(e for i,e in enumerate(E) if m>>i&1)
            deg=[0]*4
            for u,v in C: deg[u]+=1; deg[v]+=1
            if all(x in (0,2) for x in deg): expected.add(C)
        assert actual==expected; cnt['cycle_space']+=1
    # Cases include disjoint blocks, shared articulations, two cycles in one block.
    graphs=[(1,[]),(3,[(0,1),(1,2)]),(3,[(0,1),(1,2),(0,2)]),
            (5,[(0,1),(1,2),(0,2),(2,3),(3,4),(2,4)]),
            (4,[(0,1),(1,2),(2,3),(0,3),(0,2)]),
            (6,[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5)]),
            (6,[(0,1),(0,2),(0,3),(0,4),(0,5)]),
            (4,all_edges)]
    for n,E in graphs:
        for _ in range(3):
            r=rng.choice([1,2]); S,U,V=rand_data(rng,n,r,E)
            if _==0: # rank-zero dense contribution, represented by one zero column
                U=[[0] for i in range(n)]; V=[[0] for i in range(n)]; r=1
            X=[[rng.choice([-1,0,1,2]) for _ in range(r)] for _ in range(r)]
            for t in [-2,0,1,3]:
                assert block_Q(S,U,V,X,t)==direct_Q(S,U,V,X,t), (S,U,V,X,t)
                cnt['signed_block_Q']+=1
            for z in [r,r+1]:
                t=rng.choice([-1,0,2]); assert block_Q(S,U,V,X,t,z)==direct_Q(S,U,V,X,t,z)
                cnt['palette_Q']+=1
            q=2; x=[rng.choice([-1,0,1,2]) for _ in range(q*r)]; y=[rng.choice([-1,0,1,2]) for _ in range(q*r)]
            assert colored_block(S,U,V,q,x,y)==direct_colored(S,U,V,q,x,y)
            cnt['colored_block']+=1
    for r in [1,2]:
        for t in [-2,0,1,3]:
            P=exp_traces(r,5,t)
            for m in simplex(5,r*r):
                assert prod_fact(m)*P.get(m,0)==completion_direct(m,r,t), (r,t,m)
                cnt['dense_completion']+=1
    # Full end-to-end interpolation, signed rational entries included.
    for n,r,E in [(1,1,[]),(2,1,[(0,1)]),(3,1,graphs[2][1]),(3,2,graphs[2][1]),(4,1,graphs[4][1]),(5,1,graphs[3][1])]:
        S,U,V=rand_data(rng,n,r,E)
        if n==3 and r==2:
            S=[[F(x,3) for x in row] for row in S]; U=[[F(x,2) for x in row] for row in U]
        actual=full_pipeline(S,U,V); expected=brute_profile(matrix(S,U,V))
        assert actual==expected,(n,r,actual,expected)
        cnt['full_pipeline']+=1
    for n,E in [(1,[]),(2,[(0,1)]),(3,graphs[2][1])]:
        S,U,V=rand_data(rng,n,1,E)
        expected=brute_profile(matrix(S,U,V))
        for q in [1,2]:
            assert fixed_pipeline(S,U,V,q)==peval(expected,q)
            cnt['fixed_pipeline']+=1
    # Complete positive rank-one background plus bidirected path.
    n=6; S=[[0]*n for _ in range(n)]
    for i in range(n-1): S[i][i+1]=S[i+1][i]=1
    A=matrix(S,[[1]]*n,[[1]]*n)
    profile=brute_profile(A)
    assert full_pipeline(S,[[1]]*n,[[1]]*n)==profile
    print('Example profile for J + bidirected path on 6 vertices:',profile)
    print('Illustrative example also independently verified by full pipeline.')
    for k,v in cnt.items(): print(f'{k}: {v} passed')
    print('TOTAL:',sum(cnt.values()),'exact comparisons passed')
    print('Reference uses local exhaustive edge enumeration, not fast clique contraction.')

if __name__=='__main__': run()
