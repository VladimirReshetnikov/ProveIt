"""ForkDistinct executable specification (Python 3, exact integers).

The dynamic tree, path-copy occurrence sets, predecessor deltas, canonical cells,
heavy/light Gram cache, and delayed-prefix correction are implemented. Python dicts
stand in for deterministic balanced dictionaries. Dense kernel is classical, and
the epoch build is synchronous with delayed publication, not a real-time scheduler.
"""
from dataclasses import dataclass
from collections import Counter, defaultdict
from itertools import combinations_with_replacement


def power2(n):
    return 1 << max(0, (n-1).bit_length())


@dataclass(frozen=True, slots=True)
class PNode:
    left: object = None
    right: object = None
    value: object = None
    count: int = 0


def size(t):
    return 0 if t is None else t.count


def pget(t, i, base):
    while t is not None and base > 1:
        base //= 2
        if i < base:
            t = t.left
        else:
            t, i = t.right, i-base
    return None if t is None else t.value


def pset(t, i, value, base):
    if base == 1:
        return None if value is None else PNode(value=value, count=1)
    a, b = (None, None) if t is None else (t.left, t.right)
    half = base//2
    if i < half:
        a = pset(a, i, value, half)
    else:
        b = pset(b, i-half, value, half)
    return None if a is None and b is None else PNode(a, b, count=size(a)+size(b))


def rank(t, i, base):
    """Number of present positions strictly below i."""
    if t is None or i <= 0:
        return 0
    if i >= base:
        return size(t)
    h = base//2
    if i <= h:
        return rank(t.left, i, h)
    return size(t.left)+rank(t.right, i-h, h)


def select(t, k, base):
    assert 0 <= k < size(t)
    off = 0
    while base > 1:
        base //= 2
        s = size(t.left)
        if k < s:
            t = t.left
        else:
            t, k, off = t.right, k-s, off+base
    return off


@dataclass(frozen=True, slots=True)
class State:
    array: object
    occ: object


@dataclass(slots=True)
class Version:
    state: State
    parent: int
    old: int = -1
    new: int = -1
    delta: tuple = ()


class History:
    def __init__(self, values, alphabet, cap):
        assert len(values) and 1 <= cap <= len(values)
        assert all(0 <= x < alphabet for x in values)
        self.n, self.alphabet, self.K = len(values), alphabet, cap
        self.pb, self.kb = power2(self.n+1), power2(alphabet)
        a = o = None
        for p, key in enumerate(values, 1):
            a = pset(a, p, key, self.pb)
            r = pget(o, key, self.kb)
            o = pset(o, key, pset(r, p, True, self.pb), self.kb)
        self.versions = [Version(State(a,o), -1)]

    def get(self, v, p):
        return pget(self.versions[v].state.array, p, self.pb)

    def occ(self, state, key):
        return pget(state.occ, key, self.kb)

    def atom(self, state, p, j):
        c = pget(state.array, p, self.pb)
        r = self.occ(state,c)
        i = rank(r,p,self.pb)
        prev = p if j == 0 else select(r,i-j,self.pb) if i >= j else 0
        return (j,p,prev,c)

    def atoms(self, v):
        st = self.versions[v].state
        return [self.atom(st,p,j) for p in range(1,self.n+1) for j in range(self.K+1)]

    def count(self, v, key, l, r):
        s = self.occ(self.versions[v].state,key)
        return rank(s,r,self.pb)-rank(s,l,self.pb)

    def append(self, v, p, c):
        assert 0 <= v < len(self.versions) and 1 <= p <= self.n and 0 <= c < self.alphabet
        old = self.get(v,p)
        st = self.versions[v].state
        if old == c:
            self.versions.append(Version(st,v,old,c,()))
            return len(self.versions)-1
        ro, rn = self.occ(st,old), self.occ(st,c)
        affected = {p}
        for r in (ro,rn):
            k = rank(r,p+1,self.pb)
            affected.update(select(r,i,self.pb) for i in range(k,min(k+self.K,size(r))))
        o = pset(st.occ,old,pset(ro,p,None,self.pb),self.kb)
        o = pset(o,c,pset(rn,p,True,self.pb),self.kb)
        newst = State(pset(st.array,p,c,self.pb),o)
        delta = []
        for q in sorted(affected):
            for j in range(self.K+1):
                a,b = self.atom(st,q,j),self.atom(newst,q,j)
                if a != b:
                    delta.extend(((a,-1),(b,1)))
        self.versions.append(Version(newst,v,old,c,tuple(delta)))
        return len(self.versions)-1

    def anchor(self, v, cutoff):
        keys=set()
        while v > cutoff:
            x=self.versions[v]
            if x.old != x.new:
                keys.update((x.old,x.new))
            v=x.parent
        return v,keys


def anc(base, x):
    i = base+x
    while i:
        yield i
        i //= 2


def cover(base, l, r):
    l += base; r += base
    ans=[]
    while l < r:
        if l & 1:
            ans.append(l); l+=1
        if r & 1:
            r-=1; ans.append(r)
        l//=2; r//=2
    return ans


def sparse_dot(a,b):
    if len(a)>len(b):
        a,b=b,a
    return sum(x*b.get(k,0) for k,x in a.items())


class Gram:
    def __init__(self,t,deferred=False):
        assert t>=1
        self.t,self.deferred=t,deferred
        self.vec={}; self.heavy=set(); self.table={}; self.next=0
        self.stats=Counter()

    def new(self):
        i=self.next; self.next+=1; self.vec[i]={}; return i

    @staticmethod
    def pair(i,j):
        return (i,j) if i<=j else (j,i)

    def promote(self,i):
        for j in self.heavy | {i}:
            self.table[self.pair(i,j)]=sparse_dot(self.vec[i],self.vec[j])
        self.heavy.add(i); self.stats['promotions']+=1

    def demote(self,i):
        for j in self.heavy:
            del self.table[self.pair(i,j)]
        self.heavy.remove(i); self.stats['demotions']+=1

    def add(self,i,c,d):
        if not d:
            return
        a=self.vec[i]; old=a.get(c,0); new=old+d
        if not self.deferred and i in self.heavy:
            for j in self.heavy:
                incr=(2*d*old+d*d) if j==i else d*self.vec[j].get(c,0)
                self.table[self.pair(i,j)]+=incr
        if new:
            a[c]=new
        else:
            a.pop(c,None)
        if not self.deferred:
            if i in self.heavy and len(a)<self.t:
                self.demote(i)
            elif i not in self.heavy and len(a)>2*self.t:
                self.promote(i)
        self.stats['coordinate_changes']+=1

    def destroy(self,i):
        if i in self.heavy:
            self.demote(i)
        del self.vec[i]

    def dot(self,i,j):
        if i in self.heavy and j in self.heavy:
            self.stats['heavy_queries']+=1
            return self.table[self.pair(i,j)]
        self.stats['light_queries']+=1
        return sparse_dot(self.vec[i],self.vec[j])

    def seal(self,rare_threshold=None):
        """Static sparse-column split; classical exact dense kernel."""
        assert self.deferred
        self.heavy={i for i,a in self.vec.items() if len(a)>self.t}
        ids=sorted(self.heavy)
        self.table={self.pair(i,j):0 for i,j in combinations_with_replacement(ids,2)}
        inv=defaultdict(list)
        for i in ids:
            for c,x in self.vec[i].items():
                inv[c].append((i,x))
        if rare_threshold is None:
            rare_threshold=max(1,int(sum(map(len,self.vec.values()))**0.3))
        common=[]
        for c,es in inv.items():
            if len(es)>rare_threshold:
                common.append(c)
            else:
                self.stats['rare_columns']+=1
                for (i,x),(j,y) in combinations_with_replacement(es,2):
                    self.table[self.pair(i,j)]+=x*y
        self.stats['dense_columns']+=len(common)
        for i,j in combinations_with_replacement(ids,2):
            self.table[i,j]+=sum(self.vec[i].get(c,0)*self.vec[j].get(c,0) for c in common)
        self.deferred=False

    def verify(self):
        assert all(self.t <= len(self.vec[i]) for i in self.heavy)
        assert all(len(a)<=2*self.t for i,a in self.vec.items() if i not in self.heavy)
        assert len(self.table)==len(self.heavy)*(len(self.heavy)+1)//2
        for i,j in combinations_with_replacement(sorted(self.heavy),2):
            assert self.table[i,j]==sparse_dot(self.vec[i],self.vec[j])


class Leaf:
    __slots__=('atom','parent','cells','size','left','right')
    def __init__(self,atom=None):
        self.atom=atom; self.parent=None; self.cells={}; self.size=1
        self.left=self.right=None


class Branch:
    __slots__=('parent','cells','size','left','right','atom')
    def __init__(self,left,right):
        self.parent=None; self.cells={}; self.left=left; self.right=right
        left.parent=right.parent=self
        self.size=left.size+right.size; self.atom=None


class Tape:
    def __init__(self,h,cutoff,t):
        self.h=h; self.gram=Gram(t,deferred=True); self.stats=Counter()
        self.entry={v:Leaf() for v in range(cutoff+1)}
        self.exit={v:Leaf() for v in range(cutoff+1)}
        children=[[] for _ in range(cutoff+1)]
        for v in range(1,cutoff+1):
            children[h.versions[v].parent].append(v)
        leaves=[Leaf((a,1)) for a in h.atoms(0)]
        # Iterative DFS, so a long version chain does not use the Python stack.
        stack=[(0,False)]
        while stack:
            v,closing=stack.pop()
            delta=h.versions[v].delta
            if not closing:
                leaves.extend(Leaf(x) for x in delta)
                leaves.append(self.entry[v]); stack.append((v,True))
                stack.extend((u,False) for u in reversed(children[v]))
            else:
                leaves.append(self.exit[v]); leaves.extend(Leaf((a,-d)) for a,d in reversed(delta))
        self.root=self.build(leaves,0,len(leaves))
        self.gram.seal()

    def celladd(self,node,k,c,d):
        vid=node.cells.get(k)
        if vid is None:
            vid=self.gram.new(); node.cells[k]=vid
        self.gram.add(vid,c,d)
        if not self.gram.vec[vid]:
            self.gram.destroy(vid); del node.cells[k]

    def atomadd(self,node,atom):
        if atom is None:
            return
        (j,p,prev,c),d=atom
        for a in anc(self.h.pb,p):
            for b in anc(self.h.pb,prev):
                for z in anc(self.h.kb,c):
                    self.celladd(node,(j,a,b,z),c,d)

    def combine(self,node):
        for child in (node.left,node.right):
            for k,vid in child.cells.items():
                for c,d in self.gram.vec[vid].items():
                    self.celladd(node,k,c,d)

    def build(self,leaves,l,r):
        if r-l==1:
            node=leaves[l]; node.parent=None; self.atomadd(node,node.atom); return node
        m=(l+r)//2
        node=Branch(self.build(leaves,l,m),self.build(leaves,m,r))
        self.combine(node); return node

    def rebuild(self,node):
        par=node.parent; left=par is not None and node is par.left
        stack=[node]; leaves=[]
        while stack:
            x=stack.pop()
            for vid in list(x.cells.values()): self.gram.destroy(vid)
            x.cells={}
            if x.left is None: leaves.append(x)
            else: stack.extend((x.right,x.left))
        fresh=self.build(leaves,0,len(leaves)); fresh.parent=par
        if par is None: self.root=fresh
        elif left: par.left=fresh
        else: par.right=fresh
        self.stats['rebuilds']+=1; self.stats['rebuild_leaves']+=len(leaves)

    def insert_before(self,target,leaf):
        par=target.parent; left=par is not None and target is par.left
        self.atomadd(leaf,leaf.atom)
        b=Branch(leaf,target); self.combine(b); b.parent=par
        if par is None: self.root=b
        elif left: par.left=b
        else: par.right=b
        bad=None; x=par
        while x is not None:
            x.size+=1; self.atomadd(x,leaf.atom)
            if 4*max(x.left.size,x.right.size)>3*x.size: bad=x
            x=x.parent
        if bad is not None: self.rebuild(bad)

    def append(self,v):
        rec=self.h.versions[v]; target=self.exit[rec.parent]
        en,ex=Leaf(),Leaf(); self.entry[v]=en; self.exit[v]=ex
        for a in rec.delta: self.insert_before(target,Leaf(a))
        self.insert_before(target,en); self.insert_before(target,ex)
        for a,d in reversed(rec.delta): self.insert_before(target,Leaf((a,-d)))

    def cells(self,v,l,r,k,lo,hi):
        assert 1<=l<=r<=self.h.n+1 and 1<=k<=self.h.K and 0<=lo<=hi<=self.h.alphabet
        if l==r or lo==hi: return []
        x=self.entry[v]; nodes=[]
        while x.parent is not None:
            if x is x.parent.right: nodes.append(x.parent.left)
            x=x.parent
        ps=cover(self.h.pb,l,r); qs=cover(self.h.pb,0,l); ks=cover(self.h.kb,lo,hi)
        out=[]
        for node in nodes:
            for j,sign in ((k,1),(k-1,-1)):
                for p in ps:
                    for q in qs:
                        for z in ks:
                            vid=node.cells.get((j,p,q,z))
                            if vid is not None: out.append((vid,sign))
        return out

    def overlap(self,v,l,r,k,u,s,e,j,lo,hi):
        a=self.cells(v,l,r,k,lo,hi); b=self.cells(u,s,e,j,lo,hi)
        return sum(x*y*self.gram.dot(i,h) for i,x in a for h,y in b)

    def verify(self):
        used=set()
        def rec(x):
            if x.left is None:
                assert x.size==1
                expected={}
                if x.atom is not None:
                    (j,p,q,c),d=x.atom
                    for a in anc(self.h.pb,p):
                        for b in anc(self.h.pb,q):
                            for z in anc(self.h.kb,c): expected[j,a,b,z]={c:d}
            else:
                assert x.left.parent is x and x.right.parent is x
                assert x.size==x.left.size+x.right.size
                assert 4*max(x.left.size,x.right.size)<=3*x.size
                expected=defaultdict(Counter)
                for child in (x.left,x.right):
                    for k,a in rec(child).items(): expected[k].update(a)
                expected={k:{c:d for c,d in a.items() if d} for k,a in expected.items()}
                expected={k:a for k,a in expected.items() if a}
            actual={k:self.gram.vec[i] for k,i in x.cells.items()}
            assert actual==expected
            used.update(x.cells.values()); return actual
        assert self.root.parent is None; rec(self.root)
        assert used==set(self.gram.vec); self.gram.verify()


class QueryMixin:
    def count(self,v,l,r,k=1,lo=0,hi=None):
        return self.overlap(v,l,r,k,v,l,r,k,lo,hi)

    def union(self,v,l,r,k,u,s,e,j,lo=0,hi=None):
        return self.count(v,l,r,k,lo,hi)+self.count(u,s,e,j,lo,hi)-self.overlap(v,l,r,k,u,s,e,j,lo,hi)

    def symmetric_difference(self,v,l,r,k,u,s,e,j,lo=0,hi=None):
        return self.count(v,l,r,k,lo,hi)+self.count(u,s,e,j,lo,hi)-2*self.overlap(v,l,r,k,u,s,e,j,lo,hi)

    def select_common(self,v,l,r,k,u,s,e,j,rank0,lo=0,hi=None):
        if hi is None: hi=self.h.alphabet
        if not 0<=rank0<self.overlap(v,l,r,k,u,s,e,j,lo,hi): return None
        while hi-lo>1:
            m=(lo+hi)//2
            q=self.overlap(v,l,r,k,u,s,e,j,lo,m)
            if rank0<q: hi=m
            else: lo=m; rank0-=q
        return lo

    def clipped_multiset(self,v,l,r,u,s,e,cap=None):
        if cap is None: cap=self.h.K
        return sum(self.overlap(v,l,r,k,u,s,e,k) for k in range(1,cap+1))


class ForkDistinct(QueryMixin):
    def __init__(self,values,alphabet,K,t):
        self.h=History(values,alphabet,K); self.tape=Tape(self.h,0,t)
    def assign(self,v,p,c):
        w=self.h.append(v,p,c); self.tape.append(w); return w
    def overlap(self,v,l,r,k,u,s,e,j,lo=0,hi=None):
        if hi is None: hi=self.h.alphabet
        return self.tape.overlap(v,l,r,k,u,s,e,j,lo,hi)
    def bulk_rebuild(self):
        self.tape=Tape(self.h,len(self.h.versions)-1,self.tape.gram.t)


class EpochDistinct(QueryMixin):
    """Semantic simulation of the real-time schedule (build is NOT time-sliced)."""
    def __init__(self,values,alphabet,K,t,B):
        self.h=History(values,alphabet,K); self.t=t; self.B=B
        self.cutoff=0; self.active=Tape(self.h,0,t); self.pending=None
    def assign(self,v,p,c):
        w=self.h.append(v,p,c)
        if w%self.B==0:
            if self.pending is not None:
                self.cutoff,self.active=self.pending
            self.pending=(w,Tape(self.h,w,self.t))
        assert w-self.cutoff<=2*self.B
        return w
    def overlap(self,v,l,r,k,u,s,e,j,lo=0,hi=None):
        if hi is None: hi=self.h.alphabet
        a,keys1=self.h.anchor(v,self.cutoff); b,keys2=self.h.anchor(u,self.cutoff)
        ans=self.active.overlap(a,l,r,k,b,s,e,j,lo,hi)
        for c in keys1|keys2:
            if lo<=c<hi:
                ans+=int(self.h.count(v,c,l,r)>=k and self.h.count(u,c,s,e)>=j)
                ans-=int(self.h.count(a,c,l,r)>=k and self.h.count(b,c,s,e)>=j)
        return ans
