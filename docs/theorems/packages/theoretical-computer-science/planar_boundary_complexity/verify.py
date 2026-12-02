#!/usr/bin/env python3
"""Explicit graph compiler and finite checks for planar boundary hard-core hardness.
Only the local identities and finite instances are tested, not imported lower bounds.
Requires Python >=3.10, networkx >=3.0.
"""
import argparse, itertools, json, math, heapq
from fractions import Fraction as Q
from pathlib import Path
import networkx as nx

class Graph:
    def __init__(self):
        self.g=nx.Graph(); self.w={}; self.boundary=[]; self.parities=0
    def v(self,w=1):
        u=len(self.w); self.w[u]=w; self.g.add_node(u)
        if isinstance(w,str): self.boundary.append(u)
        return u
    def e(self,u,v):
        assert u!=v and not self.g.has_edge(u,v); self.g.add_edge(u,v)
    def path(self,u,v,weights):
        for w in weights:
            z=self.v(w); self.e(u,z); u=z
        self.e(u,v)
    def eq(self,u,v): self.path(u,v,[-1,-1,1,-1,-1])
    def parity(self,ports):
        # Each midpoint's -2 activity is implemented by (-1)--(-1)--(+1).
        c=self.v(-1)
        for u in ports:
            m=self.v(-1); p=self.v(-1); q=self.v(1)
            self.e(c,m); self.e(m,u); self.e(m,p); self.e(p,q)
        self.parities+=1
    def add(self):
        p,b,q=[self.v() for _ in range(3)]
        self.parity((p,b,q)); self.e(p,b); return p,b,q
    def pin(self,value):
        p=self.v()
        if value==0:
            u=self.v(); self.e(p,u)
        else: u=p
        self.e(u,self.v(-1)); return p
    def crossing(self):
        a,b,c,d,e=[self.v() for _ in range(5)]
        self.parity((a,b,c)); self.parity((c,b,d)); self.parity((c,d,e))
        return {'W':a,'S':b,'E':d,'N':e}
    def check(self,positive=False,subcubic=False):
        assert nx.is_connected(self.g)
        assert not nx.number_of_selfloops(self.g)
        if subcubic: assert max(dict(self.g.degree()).values())<=3
        if positive: assert all(w==1 or isinstance(w,str) for w in self.w.values())
        h=self.g.copy(); apex=len(self.w); h.add_node(apex); h.add_edges_from((apex,v) for v in self.boundary)
        ok,emb=nx.check_planarity(h); assert ok, 'boundary not cofacial'
        return emb
    def write(self,path,**meta):
        Path(path).write_text(json.dumps({'metadata':meta,'weights':self.w,'boundary':self.boundary,'edges':list(self.g.edges())},separators=(',',':'))+'\n')

def compiler(n):
    """Ports along baseline; vertical/horizontal/vertical wires at unique heights."""
    B=Graph(); nodes=[]; wires=[]
    def node(ports):
        i=len(nodes); nodes.append(tuple(ports)); return i
    def link(a,pa,b,pb): wires.append(((a,pa),(b,pb)))
    rows=[[node(B.add()) for j in range(n)] for i in range(n)]
    cols=[[node(B.add()) for i in range(n)] for j in range(n)]
    for line in rows+cols:
        p=node((B.pin(0),)); q=node((B.pin(1),))
        link(p,0,line[0],0); link(line[-1],2,q,0)
        for i in range(n-1): link(line[i],2,line[i+1],0)
    for i in range(n):
        for j in range(n):
            a=B.v(); x=B.v(f'x_{i}_{j}'); B.eq(a,x)
            k=node((a,a)); link(k,0,rows[i][j],1); link(k,1,cols[j][i],1)
    px={}; p=0
    for i,ports in enumerate(nodes):
        for j in range(len(ports)): px[i,j]=p; p+=1
    data=[]
    for k,(a,b) in enumerate(wires):
        if px[a]>px[b]: a,b=b,a
        data.append((px[a],px[b],k+1,a,b))
    events=[[] for _ in data]; count=0
    for e,(l,r,h,_,_) in enumerate(data):
        for f,(l2,r2,h2,_,_) in enumerate(data):
            if h>=h2: continue
            for x,asc in [(l2,True),(r2,False)]:
                if l<x<r:
                    c=B.crossing(); count+=1
                    events[e].append((h+x-l,c['W'],c['E']))
                    t=h if asc else h2+(r2-l2)+(h2-h)
                    events[f].append((t,c['S'] if asc else c['N'],c['N'] if asc else c['S']))
    for (l,r,h,a,b),seq in zip(data,events):
        u=nodes[a[0]][a[1]]
        for _,v,z in sorted(seq): B.eq(u,v); u=z
        B.eq(u,nodes[b[0]][b[1]])
    assert B.parities==2*n*n+3*count
    return B,count

def split(B):
    """Use embedding around each vertex; assign each edge a different clone."""
    emb=B.check(); C=Graph(); remap={}
    for v in B.g:
        neighbors=list(emb.neighbors_cw_order(v)); d=len(neighbors)
        w=B.w[v]
        if d>3 or (w==-1 and d>2):
            p=C.v(w)
            for u in neighbors:
                q=C.v(); C.eq(p,q); p=q; remap[v,u]=q
        else:
            p=C.v(w)
            for u in neighbors: remap[v,u]=p
    for u,v in B.g.edges(): C.e(remap[u,v],remap[v,u])
    C.parities=B.parities
    C.check(subcubic=True)
    assert all(C.g.degree(v)<=2 for v,w in C.w.items() if w==-1)
    return C

def stretch(B,L):
    assert L%6==4
    C=Graph(); remap={u:C.v(w) for u,w in B.w.items()}
    for u,v in B.g.edges(): C.path(remap[u],remap[v],[-1]*(L-1))
    C.parities=B.parities
    return C,(-1)**B.g.number_of_edges()

def base(n,L=None):
    B,c=compiler(n); C=split(B)
    L=L or (6*math.ceil(math.log2(n+2))+4)
    H,sign=stretch(C,L)
    factor=sign*(-2)**B.parities
    return H,{'n':n,'crossings':c,'parity_gadgets':B.parities,'stretch_length':L,
              'signed_factor':str(factor),'vertices':len(H.w),'negative_vertices':sum(w==-1 for w in H.w.values())}

def tree_counts(bits):
    # Rooted spine begins with a leaf. A bit appends a parent and optional leaf.
    # A,B are counts conditioned on root absent,present.
    a=b=1
    for bit in bits:
        a,b=(a+b)*(2 if bit=='1' else 1),a
    return a,b

def decorate(H,bits):
    G=Graph(); mp={u:G.v(w if isinstance(w,str) else 1) for u,w in H.w.items()}
    for u,v in H.g.edges(): G.e(mp[u],mp[v])
    m=0
    for u,w in H.w.items():
        if w!=-1: continue
        assert H.g.degree(u)<=2; m+=1
        t=G.v()
        for bit in bits:
            p=G.v(); G.e(p,t)
            if bit=='1': G.e(p,G.v())
            t=p
        G.e(mp[u],t)
    a,b=tree_counts(bits)
    return G,Q(a,a+b),(a+b)**m

def bits_for(j,k): return format(j,f'0{k}b') if k else ''

def union(H,limit=2_000_000):
    """Full connected positive graph. A safety guard avoids accidental huge allocations."""
    m=sum(w==-1 for w in H.w.values()); k=m.bit_length()
    estimate=(m+1)*(len(H.w)+m*(2*k+1))+m
    if estimate>limit: raise ValueError(f'upper size estimate {estimate:,} exceeds --limit; use --sample or raise limit')
    U=Graph(); prior=None; meta=[]
    for j in range(m+1):
        bits=bits_for(j,k); G,t,scale=decorate(H,bits)
        mp={u:U.v(f'c{j}_{w}' if isinstance(w,str) else 1) for u,w in G.w.items()}
        for u,v in G.g.edges(): U.e(mp[u],mp[v])
        a=mp[G.boundary[0]]
        if prior is not None:
            switch=U.v(f'switch_{j}'); U.e(prior,switch); U.e(switch,a)
        prior=a
        meta.append({'copy':j,'t':str(t),'scale':str(scale)})
    return U,meta

def signature(B,ports):
    internal=[v for v in B.g if v not in ports]; table={}
    for states in itertools.product((0,1),repeat=len(ports)):
        s=0
        for bits in itertools.product((0,1),repeat=len(internal)):
            chosen={v for v,b in zip(ports,states) if b}|{v for v,b in zip(internal,bits) if b}
            if any(u in chosen and v in chosen for u,v in B.g.edges()): continue
            s+=math.prod(B.w[v] for v in chosen if v in internal)
        table[states]=s
    return table

def eval_z(B,values,maxwidth=22):
    """Exact signed evaluation by min-degree variable elimination (small instances)."""
    # factors are (ordered variable tuple, dense bit-indexed table)
    factors={}; inc={v:set() for v in B.g}; graph={v:set(B.g[v]) for v in B.g}; nextid=0
    def put(vs,table):
        nonlocal nextid
        i=nextid; nextid+=1; factors[i]=(vs,table)
        for v in vs: inc[v].add(i)
    for v,w in B.w.items(): put((v,),[1,values.get(w,w)])
    for u,v in B.g.edges(): put((u,v),[1,1,1,0])
    queue=[(len(z),v) for v,z in graph.items()]; heapq.heapify(queue); result=1; width=0
    while graph:
        d,v=heapq.heappop(queue)
        if v not in graph or d!=len(graph[v]): continue
        nbr=sorted(graph[v]); width=max(width,len(nbr))
        if len(nbr)>maxwidth: raise RuntimeError(f'elimination width exceeds {maxwidth}')
        pos={u:i for i,u in enumerate(nbr)}; pos[v]=len(nbr)
        fs=[factors.pop(i) for i in inc[v]]
        for i in inc[v]:
            for u in graph[v]: inc[u].discard(i)
        maps=[([pos[u] for u in vs],tab) for vs,tab in fs]
        out=[]
        for mask in range(1<<len(nbr)):
            ans=0
            for bit in (0,1):
                mask2=mask|(bit<<len(nbr)); prod=1
                for ix,tab in maps:
                    j=sum(((mask2>>p)&1)<<k for k,p in enumerate(ix)); prod*=tab[j]
                    if not prod: break
                ans+=prod
            out.append(ans)
        del inc[v]; del graph[v]
        if nbr: put(tuple(nbr),out)
        else: result*=out[0]
        for u in nbr:
            graph[u].discard(v); graph[u].update(z for z in nbr if z!=u); heapq.heappush(queue,(len(graph[u]),u))
    return result,width

def lagrange(xs,x):
    return [math.prod((x-b)/(a-b) for j,b in enumerate(xs) if i!=j) for i,a in enumerate(xs)]

def tests(integration=False):
    B=Graph(); p=[B.v() for _ in range(3)]; B.parity(p)
    t=signature(B,p); assert all(v==(-2 if sum(s)%2==0 else 0) for s,v in t.items())
    print('Parity signature: all 8 entries verified (only +/-1 activities).')
    B=Graph(); p=B.add(); t=signature(B,p); assert all(v==(-2 if s[0]+s[1]==s[2] else 0) for s,v in t.items())
    print('Nonoverflowing binary addition: all 8 entries verified.')
    for val in (0,1):
        B=Graph(); p=B.pin(val); assert signature(B,[p])=={(0,):int(val==0),(1,):int(val==1)}
    B=Graph(); a,b=B.v(),B.v(); B.eq(a,b); assert signature(B,[a,b])=={(0,0):1,(0,1):0,(1,0):0,(1,1):1}
    print('Pins and equality: all entries verified.')
    for a,b,d,e in itertools.product((0,1),repeat=4):
        v=sum((-2)**3 for c in (0,1) if (a+b+c)%2==(c+b+d)%2==(c+d+e)%2==0)
        assert v==((-2)**3 if a==d and b==e else 0)
    print('Crossover: all 16 entries verified by contracting parity signatures.')
    for L in (4,10,16):
        # Matrix product, not enumeration of 2^L states.
        A=((1,1),(1,0)); D=((1,0),(0,-1)); mult=lambda a,b:tuple(tuple(sum(a[i][k]*b[k][j] for k in (0,1)) for j in (0,1)) for i in (0,1))
        R=A
        for _ in range(L-1): R=mult(mult(R,D),A)
        assert R==tuple(tuple(-v for v in row) for row in A)
    print('Even edge stretch: exact -A at lengths 4, 10, 16.')
    for k in range(1,9):
        r=[Q(b,a) for a,b in (tree_counts(bits_for(j,k)) for j in range(1<<k))]
        assert len(set(r))==2**k and all(Q(1,4)<=x<=1 for x in r)
    print('Rooted trees: distinct messages for all 510 bit strings of lengths 1 through 8.')
    # Actual signed compiler, split, stretch, and exact numeric evaluation.
    for n in ((1,) if integration else ()):
        H,meta=base(n,L=4); H.check(subcubic=True); assert nx.is_bipartite(H.g)
        vals={f'x_{i}_{j}':i*n+j+2 for i in range(n) for j in range(n)}
        p=sum(math.prod(vals[f'x_{i}_{perm[i]}'] for i in range(n)) for perm in itertools.permutations(range(n)))
        z,width=eval_z(H,vals); assert z==int(meta['signed_factor'])*p
        print(f'Signed permanent n={n}: {len(H.w)} vertices, {meta["crossings"]} crossings, elimination width {width}, permanent {p}.')
        G,t,scale=decorate(H,'101'); assert nx.is_bipartite(G.g); G.check(positive=True,subcubic=True)
        # Replace all signed activities by a common rational t for exact check.
        z0,_=eval_z(H,vals|{-1:t}); zg,_=eval_z(G,vals); assert zg==scale*z0
        print(f'  Positive tree decoration: t={t}, {len(G.w)} vertices, exact identity checked.')
    # Full connected construction on a tiny signed base, test actual interpolation.
    H=Graph(); x=H.v('x'); u=H.v(-1); v=H.v(-1); H.e(x,u); H.e(u,v)
    U,meta=union(H); U.check(positive=True,subcubic=True); assert nx.is_bipartite(U.g)
    ts=[Q(row['t']) for row in meta]; cs=lagrange(ts,Q(-1)); acc=0
    for j,row in enumerate(meta):
        val={U.w[u]:(Q(3,2) if U.w[u]==f'c{j}_x' else 0) for u in U.boundary}
        z,_=eval_z(U,val)
        val0={U.w[u]:0 for u in U.boundary}; zall,_=eval_z(U,val0)
        G,_,scale=decorate(H,bits_for(j,2)); zj0,_=eval_z(G,{'x':0})
        acc+=cs[j]*z*zj0/(zall*scale)
    true,_=eval_z(H,{'x':Q(3,2)}); assert acc==true
    print(f'Connected union and interpolation: exact toy identity on {len(U.w)} vertices.')
    print('PASS: finite verification completed; no imported complexity claim was tested.')

def main():
    p=argparse.ArgumentParser(); p.add_argument('--test',action='store_true'); p.add_argument('--integration',action='store_true'); p.add_argument('--n',type=int,default=1); p.add_argument('--mode',choices=['base','sample','full'],default='base'); p.add_argument('--index',type=int,default=0); p.add_argument('--stretch',type=int); p.add_argument('--limit',type=int,default=2_000_000); p.add_argument('--output',default='graph.json'); a=p.parse_args()
    if a.test: tests(a.integration); return
    assert a.n>=1
    H,meta=base(a.n,a.stretch)
    if a.mode=='base': G=H
    elif a.mode=='sample':
        m=meta['negative_vertices']; assert 0<=a.index<=m
        G,t,scale=decorate(H,bits_for(a.index,m.bit_length())); meta|={'t':str(t),'scale':str(scale)}
    else:
        G,rows=union(H,a.limit); meta['copies']=rows
    G.write(a.output,mode=a.mode,**meta); print(f'{len(G.w):,} vertices, {G.g.number_of_edges():,} edges -> {a.output}')
if __name__=='__main__': main()
