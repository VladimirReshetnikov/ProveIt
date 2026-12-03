"""Exact sequential reference implementation; schoolbook convolution backend.
Indexing is zero-based.  Version handles are integers.  Coefficients are mod p.
"""
from dataclasses import dataclass

class Cyclic:
    def __init__(self,n): self.n=n
    def mul(self,x,y): return (x+y)%self.n
    def inv(self,x): return (-x)%self.n

class ExtraSpecial2:
    """(a,b,z)*(c,d,w)=(a^c,b^d,z^w^parity(b&c))."""
    def __init__(self,m):
        self.m=m; self.d=1<<m; self.n=2*self.d*self.d; self.mask=self.d-1
        self.parity=[i.bit_count()&1 for i in range(self.d)]
    def unpack(self,x): return x&self.mask,(x>>self.m)&self.mask,x>>(2*self.m)
    def pack(self,a,b,z): return a|(b<<self.m)|(z<<(2*self.m))
    def mul(self,x,y):
        a,b,z=self.unpack(x); c,d,w=self.unpack(y)
        return self.pack(a^c,b^d,z^w^self.parity[b&c])
    def inv(self,x):
        a,b,z=self.unpack(x); return self.pack(a,b,z^self.parity[a&b])

def convolution(g,a,b,p):
    out=[0]*g.n
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            k=g.mul(i,j); out[k]=(out[k]+x*y)%p
    return tuple(out)

# Deterministic implicit AVL sequence of Euler tokens.  The reverse-prefix
# search locates the deepest marked ancestor without walking the version path.
class Token:
    __slots__='version','w','left','right','parent','size','height','total','suffix'
    def __init__(self,version,w=0):
        self.version=version; self.w=w; self.left=self.right=self.parent=None
        self.size=self.height=1; self.total=w; self.suffix=max(0,w)

def size(t): return t.size if t else 0
def height(t): return t.height if t else 0
def total(t): return t.total if t else 0
def suffix(t): return t.suffix if t else 0

def pull(t):
    if t.left: t.left.parent=t
    if t.right: t.right.parent=t
    t.size=1+size(t.left)+size(t.right)
    t.height=1+max(height(t.left),height(t.right))
    t.total=total(t.left)+t.w+total(t.right)
    t.suffix=max(suffix(t.right),total(t.right)+t.w+suffix(t.left))
    return t

def rot_left(t):
    r=t.right; old=t.parent; t.right=r.left; r.left=t
    pull(t); pull(r); r.parent=old; return r

def rot_right(t):
    l=t.left; old=t.parent; t.left=l.right; l.right=t
    pull(t); pull(l); l.parent=old; return l

def rebalance(t):
    pull(t)
    if height(t.left)>height(t.right)+1:
        if height(t.left.right)>height(t.left.left): t.left=rot_left(t.left)
        return rot_right(t)
    if height(t.right)>height(t.left)+1:
        if height(t.right.left)>height(t.right.right): t.right=rot_right(t.right)
        return rot_left(t)
    return t

def insert(t,k,x):
    if not t: return x
    if k<=size(t.left): t.left=insert(t.left,k,x)
    else: t.right=insert(t.right,k-size(t.left)-1,x)
    return rebalance(t)

def rank(t):
    k=size(t.left)
    while t.parent:
        par=t.parent
        if t is par.right: k+=size(par.left)+1
        t=par
    return k

class EulerMarks:
    def __init__(self):
        self.root=None; self.entry=[]; self.exit=[]
        self._add_at(0,0); self.mark(0)
    def _add_at(self,k,v):
        a,b=Token(v),Token(v)
        self.root=insert(self.root,k,a); self.root.parent=None
        self.root=insert(self.root,k+1,b); self.root.parent=None
        self.entry.append(a); self.exit.append(b)
    def add(self,parent,v): self._add_at(rank(self.exit[parent]),v)
    def mark(self,v):
        for t,w in [(self.entry[v],1),(self.exit[v],-1)]:
            t.w=w
            while t: pull(t); t=t.parent
    def nearest(self,v):
        # Decompose prefix through entry(v) into whole subtrees and singleton tokens.
        count=rank(self.entry[v])+1; segments=[]; t=self.root
        while t and count:
            if count==size(t): segments.append((t,True)); break
            left=size(t.left)
            if count<=left: t=t.left; continue
            if t.left: segments.append((t.left,True))
            segments.append((t,False)); count-=left+1; t=t.right
        s=0
        for t,whole in reversed(segments):
            if not whole:
                s+=t.w
                if s>=1: return t.version
                continue
            if s+t.suffix<1: s+=t.total; continue
            while t:
                if t.right and s+t.right.suffix>=1: t=t.right; continue
                s+=total(t.right)+t.w
                if s>=1: return t.version
                t=t.left
            raise AssertionError('invalid suffix search')
        raise AssertionError('root not marked')

@dataclass
class Version:
    parent:int
    depth:int
    index:int=-1
    delta:int=0
    side:int=0

class Base:
    def __init__(self,g,p,B):
        assert B>=1 and p>=2
        self.g=g; self.n=g.n; self.p=p; self.B=B
        self.versions=[Version(-1,0)]; self.marks=EulerMarks()
        self.scratch=[0]*self.n; self.touched=[False]*self.n
        self.witness_edges=set(); self.rebuilds=0; self.max_distance=0
    def path(self,v,a):
        path=[]
        while v!=a: path.append(v); v=self.versions[v].parent
        return path
    def anchor(self,v):
        a=self.marks.nearest(v)
        d=self.versions[v].depth-self.versions[a].depth
        self.max_distance=max(self.max_distance,d)
        return a,d
    def _new(self,parent,index,delta,side=0):
        assert 0<=index<self.n and 0<=parent<len(self.versions)
        v=len(self.versions)
        self.versions.append(Version(parent,self.versions[parent].depth+1,index,delta%self.p,side))
        self.marks.add(parent,v)
        return v
    def _charge(self,witness):
        assert len(witness)==self.B
        assert not self.witness_edges.intersection(witness)
        self.witness_edges.update(witness); self.rebuilds+=1
    def _coefficient(self,A,C,base,da,db,h):
        g=self.g; p=self.p; z=base[h]; touched=[]
        for j,y in db:
            if not self.touched[j]: self.touched[j]=True; touched.append(j)
            self.scratch[j]=(self.scratch[j]+y)%p
            z+=A[g.mul(h,g.inv(j))]*y
        for i,x in da:
            j=g.mul(g.inv(i),h)
            z+=x*(C[j]+self.scratch[j])
        for j in touched: self.touched[j]=False; self.scratch[j]=0
        return z%p
    def _changes(self,v,a,side=None):
        return [(self.versions[w].index,self.versions[w].delta) for w in self.path(v,a)
                if side is None or self.versions[w].side==side]

class CrossFork(Base):
    """Arbitrary ordered pair of historical vectors; amortized checkpoint rebuilds."""
    def __init__(self,g,initial,p=101,B=4):
        super().__init__(g,p,B); assert len(initial)==g.n
        a=tuple(x%p for x in initial)
        self.snap={0:a}; self.products={(0,0):convolution(g,a,a,p)}
    def get(self,v,i):
        a,_=self.anchor(v)
        return (self.snap[a][i]+sum(x for j,x in self._changes(v,a) if j==i))%self.p
    def assign(self,v,i,x): return self.add(v,i,x-self.get(v,i))
    def add(self,parent,index,delta):
        v=self._new(parent,index,delta); a,d=self.anchor(v)
        if d==2*self.B:
            path=self.path(v,a); mid=path[self.B]; z=list(self.snap[a])
            for j,x in self._changes(mid,a): z[j]=(z[j]+x)%self.p
            z=tuple(z)
            for c,old in self.snap.items():
                self.products[mid,c]=convolution(self.g,z,old,self.p)
                self.products[c,mid]=convolution(self.g,old,z,self.p)
            self.products[mid,mid]=convolution(self.g,z,z,self.p)
            self.snap[mid]=z; self.marks.mark(mid); self._charge(path[:self.B])
        assert self.anchor(v)[1]<2*self.B
        return v
    def query(self,v,w,h):
        a,_=self.anchor(v); c,_=self.anchor(w)
        return self._coefficient(self.snap[a],self.snap[c],self.products[a,c],
                                 self._changes(v,a),self._changes(w,c),h)

class PairFork(Base):
    """Two vectors in one version.  Optional real-time rebuilding.
    The step backend deliberately uses O(n^2) schoolbook convolution.
    """
    def __init__(self,g,A,C,p=101,B=4,realtime=False):
        super().__init__(g,p,B); assert len(A)==len(C)==g.n
        A=tuple(x%p for x in A); C=tuple(x%p for x in C)
        self.snap={0:(A,C,convolution(g,A,C,p))}; self.realtime=realtime
        self.jobs={}; self.quanta=0; self.max_steps=0
        # n^2 multiply-add steps + 3n init/copy steps + B replay + final return.
        self.budget=(g.n*g.n+3*g.n+B+2+B-1)//B
    def get(self,v,side,i):
        a,_=self.anchor(v)
        return (self.snap[a][side][i]+sum(x for j,x in self._changes(v,a,side) if j==i))%self.p
    def assign(self,v,side,i,x): return self.add(v,side,i,x-self.get(v,side,i))
    def _job(self,a,mid):
        # Yield after each elementary initialization, replay, or multiply-add.
        aa,bb,cc=self.snap[a]; A=[]; C=[]; out=[]
        for x in aa: A.append(x); yield
        for x in bb: C.append(x); yield
        v=mid
        while v!=a:
            e=self.versions[v]; arr=C if e.side else A
            arr[e.index]=(arr[e.index]+e.delta)%self.p; v=e.parent; yield
        for _ in range(self.n): out.append(0); yield
        for i,x in enumerate(A):
            for j,y in enumerate(C):
                h=self.g.mul(i,j); out[h]=(out[h]+x*y)%self.p; yield
        # Lists are never mutated after publication: no bulk tuple conversion.
        return A,C,out
    def add(self,parent,side,index,delta):
        assert side in (0,1)
        v=self._new(parent,index,delta,side); a,d=self.anchor(v)
        if self.realtime and d>=self.B:
            mid=self.path(v,a)[d-self.B]
            if mid not in self.jobs: self.jobs[mid]=self._job(a,mid)
            job=self.jobs[mid]; used=0
            for _ in range(self.budget):
                used+=1
                try: next(job)
                except StopIteration as done:
                    self.snap[mid]=done.value; self.marks.mark(mid)
                    del self.jobs[mid]; self.rebuilds+=1; break
            self.quanta+=1; self.max_steps=max(self.max_steps,used)
        elif not self.realtime and d==2*self.B:
            path=self.path(v,a); mid=path[self.B]
            job=self._job(a,mid)
            try:
                while True: next(job)
            except StopIteration as done: self.snap[mid]=done.value
            self.marks.mark(mid); self._charge(path[:self.B])
        assert self.anchor(v)[1]<2*self.B
        return v
    def query(self,v,h):
        a,_=self.anchor(v); A,C,P=self.snap[a]
        return self._coefficient(A,C,P,self._changes(v,a,0),self._changes(v,a,1),h)
