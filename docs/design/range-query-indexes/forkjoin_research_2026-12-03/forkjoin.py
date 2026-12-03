"""Executable specification of ForkJoin. Python 3.10+, standard library only.
The thin-product backend is a direct dot-product oracle, NOT AF-F14.
All intervals are zero-based, half-open; records are (key, nonnegative weight).
"""
from bisect import bisect_left
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import accumulate
from random import SystemRandom

@dataclass(frozen=True, slots=True)
class SumNode:
    total: int
    left: 'SumNode | None' = None
    right: 'SumNode | None' = None

def total(t): return 0 if t is None else t.total

def add(t, lo, hi, i, delta):
    if not delta: return t
    if hi-lo == 1:
        s = total(t)+delta
        assert s >= 0
        return SumNode(s) if s else None
    mid=(lo+hi)//2
    l,r=(t.left,t.right) if t else (None,None)
    if i<mid: l=add(l,lo,mid,i,delta)
    else: r=add(r,mid,hi,i,delta)
    s=total(l)+total(r)
    return SumNode(s,l,r) if s else None

def sum_range(t,lo,hi,a,b):
    if t is None or a>=hi or b<=lo or a>=b: return 0
    if a<=lo and hi<=b: return t.total
    m=(lo+hi)//2
    return sum_range(t.left,lo,m,a,b)+sum_range(t.right,m,hi,a,b)

def occupied(t,lo,hi,a,b):
    if t is None or a>=hi or b<=lo or a>=b: return
    if hi-lo==1:
        yield lo
    else:
        m=(lo+hi)//2
        yield from occupied(t.left,lo,m,a,b)
        yield from occupied(t.right,m,hi,a,b)

@dataclass(frozen=True, slots=True)
class PosNode:
    hist: SumNode | None
    left: 'PosNode | None' = None
    right: 'PosNode | None' = None
    record: tuple[int,int] = (0,0)

def get(t,lo,hi,i):
    if t is None: return (0,0)
    if hi-lo==1: return t.record
    m=(lo+hi)//2
    return get(t.left,lo,m,i) if i<m else get(t.right,m,hi,i)

def assign(t,lo,hi,i,old,new,U):
    if old==new: return t
    h=t.hist if t else None
    h=add(h,0,U,old[0],-old[1]); h=add(h,0,U,new[0],new[1])
    if hi-lo==1: return PosNode(h,record=new)
    m=(lo+hi)//2
    l,r=(t.left,t.right) if t else (None,None)
    if i<m: l=assign(l,lo,m,i,old,new,U)
    else: r=assign(r,m,hi,i,old,new,U)
    return PosNode(h,l,r)

def rect(t,lo,hi,a,b,c,d,U):
    if t is None or a>=hi or b<=lo or a>=b or c>=d: return 0
    if a<=lo and hi<=b: return sum_range(t.hist,0,U,c,d)
    m=(lo+hi)//2
    return rect(t.left,lo,m,a,b,c,d,U)+rect(t.right,m,hi,a,b,c,d,U)

@dataclass(frozen=True, slots=True)
class Version:
    owner: 'ForkArray'
    root: PosNode | None
    dirty: SumNode | None

class ForkArray:
    def __init__(self, records, U):
        self.base=tuple(records); self.n=len(self.base); self.U=U
        assert self.n>0 and U>0
        root=None
        for i,new in enumerate(self.base):
            assert 0<=new[0]<U and new[1]>=0
            root=assign(root,0,self.n,i,(0,0),new,U)
        self.initial=Version(self,root,None)
    def update(self,v,i,key,weight=1):
        assert v.owner is self and 0<=i<self.n and 0<=key<self.U and weight>=0
        new=(key,weight); old=self.get(v,i)
        if new==old: return v
        dirty=add(v.dirty,0,self.n,i,int(new!=self.base[i])-int(old!=self.base[i]))
        return Version(self,assign(v.root,0,self.n,i,old,new,self.U),dirty)
    def get(self,v,i): return get(v.root,0,self.n,i)
    def mass(self,v,I,keys):
        return rect(v.root,0,self.n,*I,*keys,self.U)
    def changes(self,v,I):
        for i in occupied(v.dirty,0,self.n,*I): yield i,self.base[i],self.get(v,i)

class RareRect:
    """Static weighted 2D range tree; points may repeat."""
    def __init__(self,points):
        self.x=sorted({x for x,y,w in points})
        self.n=len(self.x); self.tree={}
        bins=defaultdict(list)
        for x,y,w in points: bins[x].append((y,w))
        def build(k,l,r):
            if r-l==1: entries=sorted(bins[self.x[l]])
            else:
                m=(l+r)//2
                entries=sorted(build(k*2,l,m)+build(k*2+1,m,r))
            self.tree[k]=([y for y,w in entries],[0,*accumulate(w for y,w in entries)])
            return entries
        if self.n: build(1,0,self.n)
    def query(self,I,J):
        a,b=map(lambda t:bisect_left(self.x,t),I)
        if a>=b or J[0]>=J[1]: return 0
        def visit(k,l,r):
            if a>=r or b<=l: return 0
            if a<=l and r<=b:
                ys,ps=self.tree[k]
                return ps[bisect_left(ys,J[1])]-ps[bisect_left(ys,J[0])]
            m=(l+r)//2
            return visit(k*2,l,m)+visit(k*2+1,m,r)
        return visit(1,0,self.n)

class DotOracle:
    """Semantic oracle only: replace this with AF-F14 for the claimed bounds."""
    def __init__(self,X,Y): self.X=X; self.Y=Y
    def entry(self,i,j): return sum(a*b for a,b in zip(self.X[i],self.Y[j]))

class DenseOracle:
    """Materialized baseline, useful for differential tests."""
    def __init__(self,X,Y): self.M=[[sum(a*b for a,b in zip(x,y)) for y in Y] for x in X]
    def entry(self,i,j): return self.M[i][j]

class StaticJoin:
    def __init__(self,A,B,b,D,oracle=DotOracle):
        self.A=tuple(A); self.B=tuple(B); self.b=b
        assert b>=1 and D>=1 and len(A)>0 and len(B)>0
        count=Counter(k for k,w in self.A+self.B if w)
        n=len(A)+len(B)
        self.heavy={k for k,f in count.items() if f*D>n}
        keys=sorted(self.heavy); ids={k:i for i,k in enumerate(keys)}
        def build(R):
            occ=defaultdict(list); prefix=[]; vec=[0]*len(keys)
            for i,(k,w) in enumerate(R):
                if i%b==0: prefix.append(tuple(vec))
                if w:
                    occ[k].append((i,w))
                    if k in ids: vec[ids[k]]+=w
            if len(R)%b==0: prefix.append(tuple(vec))
            return {k:([i for i,w in v],[0,*accumulate(w for i,w in v)]) for k,v in occ.items()},prefix,occ
        self.oa,X,la=build(self.A); self.ob,Y,lb=build(self.B)
        self.oracle=oracle(X,Y)
        points=[(i,j,w*z) for k,v in la.items() if k not in self.heavy for i,w in v for j,z in lb.get(k,())]
        self.rare=RareRect(points)
    @staticmethod
    def freq(occ,key,I):
        if key not in occ:return 0
        p,s=occ[key]
        return s[bisect_left(p,I[1])]-s[bisect_left(p,I[0])]
    def split(self,I):
        a,b=I; h=self.b; l=(a+h-1)//h*h; r=b//h*h
        if l>=r: return (a,a),((a,b),)
        return (l,r),((a,l),(r,b))
    def count(self,I,J):
        assert 0<=I[0]<=I[1]<=len(self.A) and 0<=J[0]<=J[1]<=len(self.B)
        C,T=self.split(I); E,V=self.split(J)
        s=self.rare.query(I,J)
        if C[0]<C[1] and E[0]<E[1]:
            a,b=[i//self.b for i in C]; c,d=[i//self.b for i in E]; f=self.oracle.entry
            s+=f(b,d)-f(a,d)-f(b,c)+f(a,c)
        for l,r in T:
            for i in range(l,r):
                k,w=self.A[i]
                if k in self.heavy: s+=w*self.freq(self.ob,k,J)
        for l,r in V:
            for j in range(l,r):
                k,w=self.B[j]
                if k in self.heavy: s+=w*self.freq(self.oa,k,C)
        return s

class StaticDominance:
    """A.key > B.key, using the unique first different bit."""
    def __init__(self,A,B,b,D,U,oracle=DotOracle):
        self.levels=[]
        for s in range((U-1).bit_length()):
            X=[(k>>(s+1),w if (k>>s)&1 else 0) for k,w in A]
            Y=[(k>>(s+1),0 if (k>>s)&1 else w) for k,w in B]
            self.levels.append(StaticJoin(X,Y,b,D,oracle))
    def count(self,I,J): return sum(x.count(I,J) for x in self.levels)

class StaticOrdered:
    """Position predicate i<j, combined with equality or key dominance."""
    def __init__(self,A,B,b,D,U,kind,oracle=DotOracle):
        self.levels=[]
        for p in range((max(len(A),len(B))-1).bit_length()):
            if kind=='eqpos':
                X=[((i>>(p+1))*U+k,0 if (i>>p)&1 else w) for i,(k,w) in enumerate(A)]
                Y=[((j>>(p+1))*U+k,w if (j>>p)&1 else 0) for j,(k,w) in enumerate(B)]
                self.levels.append(StaticJoin(X,Y,b,D,oracle))
            else:
                for t in range((U-1).bit_length()):
                    X=[((i>>(p+1))*U+(k>>(t+1)),w if not ((i>>p)&1) and ((k>>t)&1) else 0) for i,(k,w) in enumerate(A)]
                    Y=[((j>>(p+1))*U+(k>>(t+1)),w if ((j>>p)&1) and not ((k>>t)&1) else 0) for j,(k,w) in enumerate(B)]
                    self.levels.append(StaticJoin(X,Y,b,D,oracle))
    def count(self,I,J): return sum(x.count(I,J) for x in self.levels)

class ForkJoin:
    """Two independent version trees; queries can mix arbitrary snapshots."""
    def __init__(self,A,B,b,D,U,kind='eq',oracle=DotOracle):
        assert kind in ('eq','gt','eqpos','gtpos')
        self.A=ForkArray(A,U); self.B=ForkArray(B,U); self.U=U; self.kind=kind
        self.index=(StaticJoin(A,B,b,D,oracle) if kind=='eq' else StaticDominance(A,B,b,D,U,oracle) if kind=='gt' else StaticOrdered(A,B,b,D,U,kind,oracle))
    def right_keys(self,k):return (k,k+1) if self.kind.startswith('eq') else (0,k)
    def left_keys(self,k):return (k,k+1) if self.kind.startswith('eq') else (k+1,self.U)
    def count(self,v,I,w,J):
        assert v.owner is self.A and w.owner is self.B
        assert 0<=I[0]<=I[1]<=self.A.n and 0<=J[0]<=J[1]<=self.B.n
        s=self.index.count(I,J)
        for i,old,new in self.A.changes(v,I):
            K=(max(J[0],i+1),J[1]) if self.kind.endswith('pos') else J
            s+=new[1]*self.B.mass(w,K,self.right_keys(new[0]))-old[1]*self.B.mass(w,K,self.right_keys(old[0]))
        for j,old,new in self.B.changes(w,J):
            K=(I[0],min(I[1],j)) if self.kind.endswith('pos') else I
            s+=new[1]*self.A.mass(self.A.initial,K,self.left_keys(new[0]))-old[1]*self.A.mass(self.A.initial,K,self.left_keys(old[0]))
        assert s>=0
        return s
    def select(self,v,I,w,J,k):
        """0-based rank, lexicographic (i,j,copy); weighted multiplicity."""
        if not 0<=k<self.count(v,I,w,J): raise IndexError(k)
        l,r=I
        while r-l>1:
            m=(l+r)//2; c=self.count(v,(l,m),w,J)
            if k<c:r=m
            else:l=m;k-=c
        i=l; l,r=J
        while r-l>1:
            m=(l+r)//2; c=self.count(v,(i,i+1),w,(l,m))
            if k<c:r=m
            else:l=m;k-=c
        return i,l,k
    def sample(self,v,I,w,J,rng=None):
        c=self.count(v,I,w,J)
        if not c:raise IndexError('empty join')
        return self.select(v,I,w,J,(rng or SystemRandom()).randrange(c))

class CheckpointForkJoin:
    """Optional joint-version checkpoint compiler (equality, key >).
    Same-snapshot queries only. All old handles remain queryable and updatable.
    Rebuilds are synchronous; update bound is amortized, not worst-case.
    """
    def __init__(self,A,B,b,D,U,kind='eq',oracle=DotOracle):
        self.F=ForkJoin(A,B,b,D,U,kind,oracle)
        self.b=b; self.D=D;self.oracle=oracle;self.U=U
        self.nodes=[(None,self.F.A.initial,self.F.B.initial,None,0)]
        self.marks={0:self.F.index};self.charged=set()
    def _make_index(self,A,B):
        if self.F.kind=='eq':return StaticJoin(A,B,self.b,self.D,self.oracle)
        if self.F.kind=='gt':return StaticDominance(A,B,self.b,self.D,self.U,self.oracle)
        return StaticOrdered(A,B,self.b,self.D,self.U,self.F.kind,self.oracle)
    def update(self,parent,side,i,key,weight=1):
        _,a,b,_,_=self.nodes[parent]
        T=self.F.A if side==0 else self.F.B; v=a if side==0 else b
        old=T.get(v,i);new=(key,weight);w=T.update(v,i,key,weight)
        if side==0:a=w
        else:b=w
        child=len(self.nodes); self.nodes.append((parent,a,b,(side,i,old,new),None))
        path=[]; q=child
        while q not in self.marks:
            path.append(q);q=self.nodes[q][0]
        if len(path)>2*self.b:
            assert len(path)==2*self.b+1
            # path[d] is the ancestor d edges above the child.
            q=path[self.b]
            _,va,vb,_,_=self.nodes[q]
            A=[self.F.A.get(va,j) for j in range(self.F.A.n)]
            B=[self.F.B.get(vb,j) for j in range(self.F.B.n)]
            self.marks[q]=self._make_index(A,B)
            charge=set(path[:self.b]); assert not (charge & self.charged)
            self.charged.update(charge)
        self.nodes[child]=(parent,a,b,(side,i,old,new),q)
        return child
    def count(self,v,I,J):
        _,a,b,_,q=self.nodes[v];q=v if v in self.marks else q
        _,a0,_,_,_=self.nodes[q]
        s=self.marks[q].count(I,J);z=v;steps=0
        while z!=q:
            zparent,_,_,(side,i,old,new),_=self.nodes[z]
            if side==0 and I[0]<=i<I[1]:
                K=(max(J[0],i+1),J[1]) if self.F.kind.endswith('pos') else J
                s+=new[1]*self.F.B.mass(b,K,self.F.right_keys(new[0]))-old[1]*self.F.B.mass(b,K,self.F.right_keys(old[0]))
            if side==1 and J[0]<=i<J[1]:
                K=(I[0],min(I[1],i)) if self.F.kind.endswith('pos') else I
                s+=new[1]*self.F.A.mass(a0,K,self.F.left_keys(new[0]))-old[1]*self.F.A.mass(a0,K,self.F.left_keys(old[0]))
            z=zparent;steps+=1
        assert steps<=2*self.b
        return s
