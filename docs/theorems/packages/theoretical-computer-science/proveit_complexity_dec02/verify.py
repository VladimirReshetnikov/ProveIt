#!/usr/bin/env python3
"""Exact finite checks for paper.tex. No external dependencies or fast-oracle claims."""
from fractions import Fraction as F
from itertools import product
from random import Random
from collections import defaultdict

# Rational interval arithmetic for the thin-product certificate.
class Interval:
    def __init__(self, lo, hi=None):
        self.lo=F(lo); self.hi=F(lo if hi is None else hi)
        assert self.lo <= self.hi
    @staticmethod
    def coerce(x): return x if isinstance(x, Interval) else Interval(x)
    def __add__(self, other):
        other=self.coerce(other); return Interval(self.lo+other.lo,self.hi+other.hi)
    __radd__=__add__
    def __neg__(self): return Interval(-self.hi,-self.lo)
    def __sub__(self, other): return self+-self.coerce(other)
    def __rsub__(self, other): return self.coerce(other)+-self
    def __mul__(self, other):
        other=self.coerce(other); vals=[x*y for x in (self.lo,self.hi) for y in (other.lo,other.hi)]
        return Interval(min(vals),max(vals))
    __rmul__=__mul__
    def __truediv__(self, other):
        other=self.coerce(other); assert other.lo>0 or other.hi<0
        return self*Interval(1/other.hi,1/other.lo)
    def __rtruediv__(self, other): return self.coerce(other)/self

def log_unit(x, M=24):
    x=F(x); assert 1<=x<=2
    z=(x-1)/(x+1)
    p=2*sum((z**(2*j+1)/F(2*j+1) for j in range(M)), F(0))
    return Interval(p,p+2*z**(2*M+1)/((2*M+1)*(1-z*z)))

def log(x):
    x=F(x); assert x>0
    k=0
    while x>=2: x/=2; k+=1
    while x<1: x*=2; k-=1
    return log_unit(x)+k*log_unit(F(2))

def H(x): return -x*log(x)-(1-x)*log(1-x)

def cert():
    c,t=F(89,4),F(14,125)
    lam,s=F(5343,100000),F(347,5000)
    gamma=t*log((c-1)/9)/log(4)
    q=(H(t)+t*log(9))/log(4)
    R=log(4)/(c*log(10)-c/2*H(1/c)-(c-1)*log(3)+gamma*log(4))
    bounds=[('gamma',gamma,'0.0694100','0.0694102'),('q',q,'0.4304753','0.4304756'),('R',R,'0.0534351','0.0534353')]
    for name,val,lo,hi in bounds:
        assert F(lo)<val.lo<=val.hi<F(hi)
        print(f'{name}: certified in ({lo}, {hi})')
    assert lam<R.lo and s<gamma.lo and s<F(1,2)-q.hi
    saving=lam*s/2
    assert saving==F(1854021,1000000000)>F('0.001854')
    assert F('2.81')+3*lam/2<3-saving
    assert 2+lam*(1+s/2)<3-saving
    assert (log(7)/log(2)).hi<F('2.81')
    print('Exact Triangle saving:', saving, '= 0.001854021; strict overhead/slack checks passed')

# A reference graph builder. Edge numbers uniquely identify parallel edges.
class Network:
    def __init__(self): self.edges=[]; self.blocks=[]; self.inc=defaultdict(list)
    def edge(self,u,v,d):
        e=len(self.edges); self.edges.append((u,v,d)); self.inc[u].append(e); self.inc[v].append(e); return e
    def cycle(self,vs,ds):
        es=[self.edge(vs[i],vs[(i+1)%len(vs)],ds[i]) for i in range(len(vs))]
        self.blocks.append(('cycle',list(vs),es)); return len(self.blocks)-1
    def theta(self,paths,ds):
        es=[[self.edge(p[j],p[j+1],d) for j in range(len(p)-1)] for p,d in zip(paths,ds)]
        self.blocks.append(('theta',[list(p) for p in paths],es)); return len(self.blocks)-1
    def bridge(self,u,v,d):
        e=self.edge(u,v,d); self.blocks.append(('bridge',[u,v],[e])); return len(self.blocks)-1
    def dim(self,e): return self.edges[e][2]
    def keys(self,es): return product(*(range(self.dim(e)) for e in es))
    def block_edges(self,b):
        typ,vs,es=self.blocks[b]; return sorted(sum(es,[])) if typ=='theta' else sorted(es)
    def block_inc(self,b,v): return sorted(set(self.block_edges(b)).intersection(self.inc[v]))
    def block_vertices(self,b): return sorted({v for e in self.block_edges(b) for v in self.edges[e][:2]})
    def random_data(self,rng): return {v:{k:rng.randrange(-2,3) for k in self.keys(es)} for v,es in self.inc.items()}

def brute(G,data):
    ans=0
    for idx in G.keys(range(len(G.edges))):
        p=1
        for v,es in G.inc.items(): p*=data[v][tuple(idx[e] for e in es)]
        ans+=p
    return ans

# Tiny exact reverse-mode tape; derivatives are evaluated on integer inputs.
class Tape:
    def __init__(self): self.records=[]
    def node(self,x,parents=()):
        i=len(self.records); self.records.append((x,parents)); return Var(self,i)
    def grad(self,z):
        assert z.tape is self
        adj=[0]*len(self.records); adj[z.idx]=1
        for i in range(z.idx,-1,-1):
            for j,w in self.records[i][1]: adj[j]+=adj[i]*w
        return adj
class Var:
    def __init__(self,tape,idx): self.tape=tape; self.idx=idx
    @property
    def val(self): return self.tape.records[self.idx][0]
    def __add__(self,y):
        if isinstance(y,Var):
            assert y.tape is self.tape
            return self.tape.node(self.val+y.val,((self.idx,1),(y.idx,1)))
        return self.tape.node(self.val+y,((self.idx,1),))
    __radd__=__add__
    def __mul__(self,y):
        if isinstance(y,Var):
            assert y.tape is self.tape
            return self.tape.node(self.val*y.val,((self.idx,y.val),(y.idx,self.val)))
        return self.tape.node(self.val*y,((self.idx,y),))
    __rmul__=__mul__

def get(data,v,es,vals):
    mapping=dict(zip(es,vals)); return data[v][tuple(mapping[e] for e in sorted(es))]

def matmul(A,B):
    return [[sum(A[i][j]*B[j][k] for j in range(len(B))) for k in range(len(B[0]))] for i in range(len(A))]

def primitive(G,b,data):
    typ,vs,es=G.blocks[b]
    if typ=='bridge': return sum(data[vs[0]][(i,)]*data[vs[1]][(i,)] for i in range(G.dim(es[0])))
    if typ=='cycle':
        k=len(vs); pivot=min(range(k),key=lambda j:G.dim(es[j]))
        mats=[]
        for h in range(k):
            j=(pivot+1+h)%k; prev=es[(j-1)%k]; nxt=es[j]
            mats.append([[get(data,vs[j],[prev,nxt],[x,y]) for y in range(G.dim(nxt))] for x in range(G.dim(prev))])
        M=mats[0]
        for X in mats[1:-1]: M=matmul(M,X)
        return sum(M[i][j]*mats[-1][j][i] for i in range(len(M)) for j in range(len(M[0])))
    assert typ=='theta'
    u,v=vs[0][0],vs[0][-1]
    first=[p[0] for p in es]; last=[p[-1] for p in es]
    dims=[G.dim(e) for e in first]
    keys=list(product(*(range(d) for d in dims)))
    X={k:get(data,u,first,k) for k in keys}
    for i,path in enumerate(vs):
        for j,w in enumerate(path[1:-1]):
            e,f=es[i][j:j+2]
            X={k:sum(X[k[:i]+(s,)+k[i+1:]]*get(data,w,[e,f],[s,k[i]]) for s in range(dims[i])) for k in keys}
    return sum(X[k]*get(data,v,last,k) for k in keys)

def message_algorithm(G,data,root):
    def effective(v,parent):
        retain=G.block_inc(parent,v) if parent is not None else []
        children=[b for b in range(len(G.blocks)) if b!=parent and v in G.block_vertices(b)]
        msgs=[(G.block_inc(b,v),msg(b,v)) for b in children]
        result={k:0 for k in G.keys(retain)}
        for k,x in data[v].items():
            idx=dict(zip(G.inc[v],k))
            for es,m in msgs: x*=m[tuple(idx[e] for e in es)]
            result[tuple(idx[e] for e in retain)]+=x
        return result
    def msg(b,v):
        tape=Tape()
        dummy={k:tape.node(0) for k in G.keys(G.block_inc(b,v))}
        local={u:effective(u,b) for u in G.block_vertices(b) if u!=v}
        local[v]=dummy
        z=primitive(G,b,local); a=tape.grad(z)
        return {k:a[x.idx] for k,x in dummy.items()}
    return effective(root,None)[()]

def test_gluing(rng):
    n=0
    for _ in range(35):
        G=Network(); G.cycle([0,1,2],[rng.randrange(1,4) for _ in range(3)])
        # Attach a three-path theta at vertex 1, with an internal vertex on two paths.
        G.theta([[1,3,4],[1,4],[1,5,4]],[rng.randrange(1,3) for _ in range(3)])
        G.bridge(3,6,rng.randrange(1,4)); G.cycle([6,7,8],[rng.randrange(1,3) for _ in range(3)])
        data=G.random_data(rng); expected=brute(G,data)
        for root in (0,1,3,4,6,8):
            assert message_algorithm(G,data,root)==expected; n+=1
    print('Block-tree contraction vs independent edge-index enumeration:',n,'checks')

def test_cycle(rng):
    n=0
    for k in range(3,8):
        for _ in range(10):
            G=Network(); ds=[rng.randrange(1,4) for _ in range(k)]; b=G.cycle(list(range(k)),ds)
            data=G.random_data(rng); assert primitive(G,b,data)==brute(G,data); n+=1
            r=min(ds)
            for v in range(k):
                a,bsize=ds[(v-1)%k],ds[v]
                U=[[rng.randrange(-2,3) for _ in range(bsize)] for _ in range(a)]
                V=[[rng.randrange(-2,3) for _ in range(r)] for _ in range(bsize)]
                W=[[rng.randrange(-2,3) for _ in range(a)] for _ in range(r)]
                data={}
                for j in range(k):
                    prev=(j-1)%k; nxt=j; arr={}
                    for x,y in product(range(ds[prev]),range(ds[nxt])):
                        if j==v: val=U[x][y]
                        elif j==(v+1)%k: val=V[x][y] if y<r else 0
                        elif j==(v-1)%k: val=W[x][y] if x<r else 0
                        else: val=int(x==y and x<r)
                        idx={prev:x,nxt:y}; arr[tuple(idx[e] for e in G.inc[j])]=val
                    data[j]=arr
                trace=sum(U[x][y]*V[y][z]*W[z][x] for x,y,z in product(range(a),range(bsize),range(r)))
                assert brute(G,data)==trace==primitive(G,0,data); n+=1
    print('Cycle fan and bottleneck trilinear specializations:',n,'checks')

def test_theta(rng):
    n=0
    for r in range(2,5):
        for _ in range(16):
            G=Network(); paths=[]; w=2; dims=[]
            for i in range(r):
                length=rng.randrange(1,4)
                paths.append([0]+list(range(w,w+length-1))+[1]); w+=length-1; dims.append(rng.randrange(1,3))
            b=G.theta(paths,dims); data=G.random_data(rng)
            assert primitive(G,b,data)==brute(G,data); n+=1
            _,_,es=G.blocks[b]
            for i,path in enumerate(paths):
                if len(path)<3: continue
                special=path[1]; d=dims[i]
                M=[[rng.randrange(-2,3) for _ in range(d)] for _ in range(d)]
                dd={v:dict(arr) for v,arr in data.items()}
                for j,p in enumerate(paths):
                    for h,v in enumerate(p[1:-1]):
                        e,f=es[j][h:h+2]
                        dd[v]={tuple({e:x,f:y}[q] for q in G.inc[v]): (M[x][y] if v==special else int(x==y)) for x,y in product(range(dims[j]),repeat=2)}
                first=[p[0] for p in es]; last=[p[-1] for p in es]
                trace=0
                for key in product(*(range(z) for z in dims)):
                    for y in range(d):
                        new=key[:i]+(y,)+key[i+1:]
                        trace+=get(dd,0,first,key)*M[key[i]][y]*get(dd,1,last,new)
                assert brute(G,dd)==trace==primitive(G,b,dd); n+=1
    print('Multi-theta mode contractions and trilinear restrictions:',n,'checks')

def omega(a,b,c):
    x,y,z=sorted(map(F,(a,b,c)),reverse=True)
    return x+y+max(F(0),(x+y)*z-x*y)**2/(4*x*y*z)
def phase(A,b): return A+b*b/(4*(A-b)) if b<=2*A/3 else 2*b

def test_formula():
    n=0
    for A0 in range(2,30):
        A=F(A0); prev=F(0)
        for i in range(1,100):
            b=A*i/100; x=phase(A,b)
            assert x==omega(b,b,A-b)>prev
            assert (x>max(A,2*b))==(3*b<2*A)
            prev=x; n+=1
    assert omega(1,1,1)==F(9,4)
    assert omega(1,2,1)==F(25,8)
    assert phase(F(4),F(1))==F(49,12)
    assert phase(F(4),F(2))==F(9,2)
    assert phase(F(6),F(4))==8
    print('Exact rational phase-law and monotonicity checks:',n)

def test_clique(rng):
    n=0
    for k in range(3,9):
        h,r=divmod(k,3)
        for _ in range(20):
            weights={(i,j,x,y):rng.randrange(-4,5) for i in range(k) for j in range(i+1,k) for x,y in product(range(2),repeat=2)}
            def w(i,x,j,y): return weights[i,j,x,y] if i<j else weights[j,i,y,x]
            for tup in product(range(2),repeat=k):
                groups=[list(range(i*h,(i+1)*h)) for i in range(3)]; tail=list(range(3*h,k))
                inner=lambda g:sum(w(i,tup[i],j,tup[j]) for z,i in enumerate(g) for j in g[z+1:])
                cross=lambda g,f:sum(w(i,tup[i],j,tup[j]) for i in g for j in f)
                u=[inner(g)+cross(g,tail) for g in groups]
                c=inner(tail)
                tri=cross(groups[0],groups[1])+u[0]+c+cross(groups[1],groups[2])+u[1]+cross(groups[2],groups[0])+u[2]
                assert tri==inner(list(range(k))); n+=1
    print('Zero-clique grouped-weight identity:',n,'checks')

if __name__=='__main__':
    cert(); rng=Random(20261202)
    test_cycle(rng); test_theta(rng); test_gluing(rng); test_formula(); test_clique(rng)
    print('ALL EXACT FINITE CHECKS PASSED')
