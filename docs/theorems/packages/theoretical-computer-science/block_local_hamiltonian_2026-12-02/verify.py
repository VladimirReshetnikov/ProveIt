#!/usr/bin/env python3
"""Exact finite-instance checks of masked exterior block messages.

Uses exhaustive small-kernel contraction, not the accepted clique backend.
Requires networkx (tested with 3.6.1); Python standard library otherwise.
"""
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod, factorial, comb
from fractions import Fraction as F
import random
import json
import networkx as nx


def bits(a):
    while a:
        b = a & -a
        yield b
        a -= b


def parity(a, b):
    """Sign of sorting canonical wedge a followed by canonical wedge b."""
    assert not (a & b)
    return -1 if sum((a >> x.bit_length()).bit_count() for x in bits(b)) % 2 else 1


def seqsign(seq):
    assert len(set(seq)) == len(seq)
    return (-1) ** sum(a > b for i, a in enumerate(seq) for b in seq[i+1:])


def vmask(v): return 3 << (2*v)

def mask(states): return sum(t[3] for t in states)


@dataclass
class Piece:
    scope: tuple
    inner: int
    table: dict


def join(a, b):
    """Lemma 4.1: join original even factors via fixed-parity messages."""
    assert not a.inner & b.inner
    scope = tuple(sorted(set(a.scope) | set(b.scope)))
    ai = {v:i for i,v in enumerate(a.scope)}
    bi = {v:i for i,v in enumerate(b.scope)}
    fixed = parity(a.inner, b.inner) * (-1)**(a.inner.bit_count()*b.inner.bit_count())
    table = defaultdict(int)
    for sa, ca in a.table.items():
        ha = mask(sa)
        assert (ha.bit_count() - a.inner.bit_count()) % 2 == 0
        for sb, cb in b.table.items():
            hb = mask(sb)
            assert (hb.bit_count() - b.inner.bit_count()) % 2 == 0
            if ha & hb: continue
            s = []
            for v in scope:
                x = sa[ai[v]] if v in ai else None
                y = sb[bi[v]] if v in bi else None
                if x is None: s.append(y); continue
                if y is None: s.append(x); continue
                c,o,i,h=x; C,O,I,H=y
                if c!=C or o+O>1 or i+I>1 or h&H: break
                s.append((c,o+O,i+I,h|H))
            else:
                table[tuple(s)] += ca*cb*fixed*parity(ha,hb)
    return Piece(scope, a.inner|b.inner, {k:v for k,v in table.items() if v})


class Instance:
    def __init__(self,S,U,V,I,J,x,y,root=0):
        self.S=S; self.n=n=len(S); self.I=set(I); self.J=set(J); self.root=root
        self.u=[sum(a*b for a,b in zip(row,x)) for row in U]
        self.v=[sum(a*b for a,b in zip(row,y)) for row in V]
        self.T=((1<<(2*n))-1) ^ sum(1<<(2*i) for i in I) ^ sum(1<<(2*j+1) for j in J)
        self.g=nx.Graph(); self.g.add_nodes_from(range(n))
        self.g.add_edges_from((i,j) for i in range(n) for j in range(i+1,n) if S[i][j] or S[j][i])
        self.blocks=[tuple(sorted((min(i,j),max(i,j)) for i,j in B)) for B in nx.biconnected_component_edges(self.g)]
        self.inc=[[] for _ in range(n)]
        for k,B in enumerate(self.blocks):
            for v in set(sum((list(e) for e in B),[])): self.inc[v].append(k)
        artificial=[]
        for i,j in zip(sorted(I),sorted(J)): artificial.extend([2*i,2*j+1])
        self.eps=seqsign(artificial+[b.bit_length()-1 for b in bits(self.T)])

    def colors(self,v):
        # 0 red, 1 blue
        if v==self.root: return (0,)
        if v in self.I or v in self.J: return (1,)
        return (0,1)

    def unit(self,v):
        return Piece((v,),0,{((c,0,0,0),):1 for c in self.colors(v)})

    def edge(self,i,j):
        tab=defaultdict(int)
        for c,C in product(self.colors(i),self.colors(j)):
            dirs=[(i,j),(j,i)]
            options=[(0,1+c) if c==C and self.S[a][b] else (0,) for a,b in dirs]
            for states in product(*options):
                ports={i:[c,0,0,0],j:[C,0,0,0]}; emit=[]; w=1
                for (a,b),s in zip(dirs,states):
                    if s==0: continue
                    w*=self.S[a][b]
                    if s==1: ports[a][1]+=1; ports[b][2]+=1
                    else:
                        ports[a][3]|=1<<(2*a); ports[b][3]|=1<<(2*b+1)
                        emit.extend([2*a,2*b+1])
                if any((1<<t)&~self.T for t in emit): continue
                tab[(tuple(ports[i]),tuple(ports[j]))]+=w*seqsign(emit)
        return Piece((i,j),0,{k:v for k,v in tab.items() if v})

    def finalize(self,p,v):
        j=p.scope.index(v); tv=self.T & vmask(v)
        tab=defaultdict(int)
        for s,c0 in p.table.items():
            c,o,i,h=s[j]; H=mask(s)
            if c==0:
                if h or tv!=vmask(v): continue
                w=(1 if o else self.u[v])*(1 if i else self.v[v])
                sign=parity(H,tv)
            else:
                if h!=tv or o or i: continue
                w=-1; sign=1
            rem=H & ~tv
            sign*=parity(tv,rem)*parity(p.inner,tv)
            tab[s[:j]+s[j+1:]]+=c0*w*sign
        return Piece(tuple(w for w in p.scope if w!=v),p.inner|tv,{k:v for k,v in tab.items() if v})

    def block(self,k,parent):
        B=self.blocks[k]; verts=set(sum((list(e) for e in B),[]))
        factors=[self.edge(*e) for e in B]
        for w in verts-{parent}:
            factors.extend(self.block(l,w) for l in self.inc[w] if l!=k)
        # Eliminate degree-two interiors first; after that enumerate the tiny
        # remaining kernel by ordinary signed joins. Reference implementation.
        degree={v:sum(v in e for e in B) for v in verts}
        for w in sorted(verts-{parent},key=lambda v:(degree[v]>2,degree[v],v)):
            touch=[f for f in factors if w in f.scope]
            factors=[f for f in factors if w not in f.scope]
            a=self.unit(w)
            for f in touch: a=join(a,f)
            factors.append(self.finalize(a,w))
        a=self.unit(parent)
        for f in factors: a=join(a,f)
        assert a.scope==(parent,)
        return a

    def eval(self):
        result=Piece((),0,{():1})
        for C in nx.connected_components(self.g):
            v=min(C); a=self.unit(v)
            for k in self.inc[v]: a=join(a,self.block(k,v))
            a=self.finalize(a,v)
            assert a.scope==()
            result=join(result,a)
        assert result.inner==self.T and result.scope==()
        return self.eps*result.table.get((),0)


def direct_q(S,U,V,I,J,x,y,root=0):
    """Independent direct version of determinant-minor/permanent filter."""
    n=len(S); I=set(I); J=set(J)
    u=[sum(a*b for a,b in zip(row,x)) for row in U]
    v=[sum(a*b for a,b in zip(row,y)) for row in V]
    total=0
    for bs in range(1<<n):
        B=[i for i in range(n) if bs>>i&1]; Bset=set(B)
        if root in Bset or not I|J<=Bset: continue
        R=[i for i in range(n) if i not in Bset]
        ib=sorted(Bset-I); jb=sorted(Bset-J)
        blue=0
        for p in permutations(jb):
            a=dict(zip(ib,p)); a.update(zip(sorted(I),sorted(J)))
            blue+=seqsign([a[i] for i in B])*prod(S[i][j] for i,j in zip(ib,p))
        # recursively enumerate each red row's sparse match or unmatched port
        def rec(i,used):
            if i==len(R): return prod(v[j] for j in R if j not in used)
            a=R[i]
            return u[a]*rec(i+1,used)+sum(S[a][j]*rec(i+1,used|{j}) for j in R if j not in used and S[a][j])
        total+=(-1)**len(B)*blue*rec(0,set())
    return total


def det(M):
    return sum(seqsign(p)*prod(M[i][j] for i,j in enumerate(p)) for p in permutations(range(len(M))))


def dense(U,V): return [[sum(a*b for a,b in zip(u,v)) for v in V] for u in U]


def hc_direct(A):
    n=len(A)
    return sum(prod(A[a][b] for a,b in zip((0,)+p,p+(0,))) for p in permutations(range(1,n)))


def indices(n,r):
    if r==0: return [()]
    return [a for a in product(range(n+1),repeat=r) if sum(a)<=n]


def newton_poly(k):
    """Coefficients of binomial(x,k), exact."""
    a=[F(1)]
    for j in range(k):
        b=[F(0)]*(len(a)+1)
        for i,c in enumerate(a): b[i]-=j*c; b[i+1]+=c
        a=b
    return [c/factorial(k) for c in a]


def full_hc(S,U,V):
    """Full simplex interpolation and factorial functional, exact small n."""
    n=len(S); r=len(U[0]); D=dense(U,V); X=indices(n,r)
    pairs=[]
    for k in range(min(r,n-1)+1):
        for I,J in product(combinations(range(1,n),k),repeat=2):
            d=det([[D[i][j] for j in J] for i in I])
            if d: pairs.append((I,J,d))
    vals={}
    for x,y in product(X,repeat=2):
        vals[x,y]=sum(d*Instance(S,U,V,I,J,x,y).eval() for I,J,d in pairs)
    answer=F(0)
    @lru_cache(None)
    def phi(a,b):
        ans=F(1)
        for i,j in zip(a,b):
            pa,pb=newton_poly(i),newton_poly(j)
            ans*=sum(pa[k]*pb[k]*factorial(k) for k in range(min(len(pa),len(pb))))
        return ans
    for a,b in product(X,repeat=2):
        coeff=sum((-1)**(sum(a)+sum(b)-sum(x)-sum(y))*prod(comb(i,j) for i,j in zip(a,x))*prod(comb(i,j) for i,j in zip(b,y))*vals[x,y] for x,y in product(product(*(range(i+1) for i in a)),product(*(range(j+1) for j in b))))
        answer+=coeff*phi(a,b)
    assert answer.denominator==1
    return int(answer)


def check_group_sign(rng, trials):
    for _ in range(trials):
        K=rng.randrange(2,8); N=rng.randrange(1,35)
        src=[[] for _ in range(K)]; tgt=[rng.randrange(K) for _ in range(N)]
        ids=list(range(N)); rng.shuffle(ids)
        for a in ids: src[rng.randrange(K)].append(a)
        target=sorted(ids,key=lambda a:(tgt[a],a)); rank={a:i for i,a in enumerate(target)}
        flat=sum(src,[]); actual=seqsign([rank[a] for a in flat])
        h=[[0]*K for _ in range(K)]; A=1; B=1
        arrivals=[[] for _ in range(K)]
        for i,seq in enumerate(src):
            s=sorted(seq,key=lambda a:(tgt[a],a)); ix={a:j for j,a in enumerate(s)}
            A*=seqsign([ix[a] for a in seq])
            for a in s: h[i][tgt[a]]^=1; arrivals[tgt[a]].append(a)
        for j in range(K): B*=seqsign(arrivals[j])
        cross=sum(h[i][j]*h[k][l] for i in range(K) for k in range(i+1,K) for j in range(K) for l in range(j))
        assert actual==A*B*(-1)**cross


def check_composition(rng,trials):
    for _ in range(trials):
        m=rng.randrange(1,8); N=2*rng.randrange(1,15)
        seq=list(range(N)); rng.shuffle(seq)
        cuts=sorted([0,N]+[2*rng.randrange(N//2+1) for _ in range(m-1)])
        U=[]; H=[]
        for a,b in zip(cuts,cuts[1:]):
            chunk=seq[a:b]; k=rng.randrange(len(chunk)+1)
            U.append(sum(1<<x for x in chunk[:k])); H.append(sum(1<<x for x in chunk[k:]))
        # Original factors even, though messages may be odd.
        flat=[x.bit_length()-1 for u,h in zip(U,H) for s in (u,h) for x in bits(s)]
        actual=seqsign(flat)
        pred=(-1)**sum(u.bit_count()*v.bit_count() for i,u in enumerate(U) for v in U[i+1:])
        uall=hall=0
        for u,h in zip(U,H):
            pred*=parity(uall,u)*parity(hall,h); uall|=u; hall|=h
        pred*=parity(uall,hall)
        assert pred==actual


def run():
    rng=random.Random(20261202); qchecks=0; fchecks=0
    check_group_sign(rng,1000); check_composition(rng,1000)
    # Cyclic blocks, articulation chains, disconnected graphs, trees, and
    # arbitrary signs; I,J can cross block boundaries or overlap.
    patterns=[(5,[(0,1),(1,2),(2,0),(2,3),(3,4),(4,2)]),
              (6,[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3)]),
              (6,[(0,1),(1,2),(2,3),(3,0),(0,4),(4,5)]),
              (5,[(0,1),(0,2),(0,3),(0,4)]),
              (6,[(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(1,5)]),
              (5,[])]
    for n,edges in patterns:
        for _ in range(24):
            S=[[0]*n for _ in range(n)]
            for i,j in edges: S[i][j]=rng.choice([-2,-1,1,2]); S[j][i]=rng.randrange(-2,3)
            r=rng.randrange(3); U=[[rng.randrange(-2,3) for _ in range(r)] for i in range(n)]; V=[[rng.randrange(-2,3) for _ in range(r)] for i in range(n)]
            root=rng.randrange(n); elig=[i for i in range(n) if i!=root]; k=rng.randrange(r+1)
            I=rng.sample(elig,k); J=rng.sample(elig,k); x=[rng.randrange(-1,3) for _ in range(r)]; y=[rng.randrange(-1,3) for _ in range(r)]
            a=Instance(S,U,V,I,J,x,y,root).eval(); b=direct_q(S,U,V,I,J,x,y,root)
            assert a==b,(S,U,V,I,J,x,y,root,a,b)
            qchecks+=1
    for n,r in [(3,0),(4,0),(5,0),(3,1),(4,1),(5,1),(3,2)]:
        for _ in range(3):
            S=[[0 if i==j or rng.randrange(3)==0 else rng.randrange(-2,3) for j in range(n)] for i in range(n)]
            U=[[rng.randrange(-2,3) for _ in range(r)] for i in range(n)]; V=[[rng.randrange(-2,3) for _ in range(r)] for i in range(n)]
            D=dense(U,V); A=[[S[i][j]+D[i][j] for j in range(n)] for i in range(n)]
            a=full_hc(S,U,V); b=hc_direct(A)
            assert a==b,(S,U,V,a,b)
            fchecks+=1
    # Deterministic nonzero crossing artificial arcs over two triangles.
    n=5; edges=patterns[0][1]; S=[[int((min(i,j),max(i,j)) in [(min(a,b),max(a,b)) for a,b in edges]) if i!=j else 0 for j in range(n)] for i in range(n)]
    U=[[1] for _ in range(n)]; V=[[1] for _ in range(n)]
    for I,J in [([1],[4]),([4],[1]),([2],[2])]:
        a=Instance(S,U,V,I,J,[2],[3]).eval(); b=direct_q(S,U,V,I,J,[2],[3]); assert a==b; qchecks+=1
    print(json.dumps({'seed':20261202,'group_inversion_checks':1000,'masked_composition_checks':1000,'block_message_vs_direct_Q_checks':qchecks,'full_HC_simplex_vs_direct_permutation_checks':fchecks,'status':'all passed','fast_clique_backend':'not implemented'},indent=2))

if __name__=='__main__': run()
