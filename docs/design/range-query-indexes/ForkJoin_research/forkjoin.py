"""Executable reference for ForkJoin's algebra and online/bulk semantics.

Python list searches and the matrix reindex on split are deliberately simple.
The asymptotic production substrates (stable AVL ranks, dynamic pair tree and
fast rectangular multiplication) are specified in paper.tex, not implemented
here. All arithmetic is exact Python integer arithmetic.
"""
from bisect import bisect_left, bisect_right
from collections import defaultdict, Counter
from dataclasses import dataclass

@dataclass(frozen=True)
class Node:
    left: object = None
    right: object = None
    cell: object = None

def make(a, l, r):
    if r-l == 1: return Node(cell=a[l])
    m=(l+r)//2
    return Node(make(a,l,m),make(a,m,r))

def get(t,l,r,i):
    if r-l==1: return t.cell
    m=(l+r)//2
    return get(t.left,l,m,i) if i<m else get(t.right,m,r,i)

def set_at(t,l,r,i,x):
    if r-l==1: return t if t.cell==x else Node(cell=x)
    m=(l+r)//2
    if i<m: return Node(set_at(t.left,l,m,i,x),t.right)
    return Node(t.left,set_at(t.right,m,r,i,x))

@dataclass(eq=False)
class Record:
    marker: object
    key: object
    weight: int

class Fenwick2:
    def __init__(self, g):
        n=self.n=len(g)
        self.a=[[0]*(n+1) for _ in range(n+1)]
        p=[[0]*(n+1) for _ in range(n+1)]
        for i in range(1,n+1):
            for j in range(1,n+1):
                p[i][j]=g[i-1][j-1]+p[i-1][j]+p[i][j-1]-p[i-1][j-1]
        for i in range(1,n+1):
            for j in range(1,n+1):
                x,y=i-(i&-i),j-(j&-j)
                self.a[i][j]=p[i][j]-p[x][j]-p[i][y]+p[x][y]
    def add(self,i,j,d):
        x=i+1
        while x<=self.n:
            y=j+1
            while y<=self.n:
                self.a[x][y]+=d; y+=y&-y
            x+=x&-x
    def pref(self,i,j):
        ans=0; x=i
        while x:
            y=j
            while y:
                ans+=self.a[x][y]; y-=y&-y
            x-=x&-x
        return ans
    def rect(self,l,r,a,b):
        return self.pref(r,b)-self.pref(l,b)-self.pref(r,a)+self.pref(l,a)

def gram(blocks, threshold):
    """Light-occurrence pairs + dense heavy Gram (schoolbook kernel)."""
    occ=defaultdict(list)
    for i,block in enumerate(blocks):
        for e in block:
            if e.weight: occ[e.key].append((i,e.weight))
    b=len(blocks); g=[[0]*b for _ in range(b)]
    heavy=[]
    for xs in occ.values():
        if len(xs)<=threshold:
            for i,a in xs:
                for j,c in xs: g[i][j]+=a*c
        else:
            col=[0]*b
            for i,a in xs: col[i]+=a
            heavy.append(col)
    for col in heavy:
        for i,a in enumerate(col):
            for j,c in enumerate(col): g[i][j]+=a*c
    return g

class Tape:
    def __init__(self, records, s, threshold):
        assert s>=1 and threshold>=1
        self.s=s; self.threshold=threshold
        self.blocks=[records[i:i+s] for i in range(0,len(records),s)] or [[]]
        self.h=[self.hist(b) for b in self.blocks]
        self.g=gram(self.blocks,threshold); self.f=Fenwick2(self.g)
        self._cache=None; self.splits=0
    @staticmethod
    def hist(block):
        h=Counter()
        for e in block: h[e.key]+=e.weight
        return h
    def change(self,i,key,w,fenwick=True):
        if not w: return
        for j in range(len(self.blocks)):
            d=w*self.h[j][key]
            if i==j:
                d=2*d+w*w; self.g[i][i]+=d
                if fenwick: self.f.add(i,i,d)
            else:
                self.g[i][j]+=d; self.g[j][i]+=d
                if fenwick: self.f.add(i,j,d); self.f.add(j,i,d)
        self.h[i][key]+=w
    def insert_before(self, target, record):
        for i,b in enumerate(self.blocks):
            if target in b:
                j=b.index(target); break
        else: raise KeyError('unknown record handle')
        b.insert(j,record); self.change(i,record.key,record.weight)
        self._cache=None
        if len(b)>2*self.s: self.split(i)
    def split(self,i):
        # Preserve relative order; move the suffix via two histogram deltas.
        moved=self.blocks[i][self.s:]; self.blocks[i]=self.blocks[i][:self.s]
        self.blocks.insert(i+1,moved); self.h.insert(i+1,Counter())
        for row in self.g: row.insert(i+1,0)
        self.g.insert(i+1,[0]*len(self.blocks))
        for e in moved:
            self.change(i,e.key,-e.weight,False)
            self.change(i+1,e.key,e.weight,False)
        self.f=Fenwick2(self.g); self.splits+=1; self._cache=None
    def index(self):
        if self._cache is None:
            a=[]; starts=[0]; by=defaultdict(list)
            for block in self.blocks:
                a.extend(block); starts.append(len(a))
            pos={e:i for i,e in enumerate(a)}
            for i,e in enumerate(a):
                if e.weight: by[e.key].append((i,e.weight))
            pref={}
            for key,xs in by.items():
                p=[0]
                for _,w in xs: p.append(p[-1]+w)
                pref[key]=([i for i,_ in xs],p)
            self._cache=(a,starts,pos,pref)
        return self._cache
    def count(self,key,l,r):
        if l>=r: return 0
        _,_,_,pref=self.index()
        if key not in pref: return 0
        ids,p=pref[key]; return p[bisect_left(ids,r)]-p[bisect_left(ids,l)]
    def interval(self,left,right):
        # Sentinels/records are excluded at the right, included at left.
        pos=self.index()[2]; return pos[left],pos[right]
    def decompose(self,l,r):
        _,starts,_,_=self.index()
        x=bisect_left(starts,l); y=bisect_right(starts,r)-1
        if x>=y: return (0,0,0,0,[(l,r)])
        cl,cr=starts[x],starts[y]
        return x,y,cl,cr,[(l,cl),(cr,r)]
    def join(self,I,J):
        l,r=I; a,b=J
        if l>=r or a>=b: return 0
        seq,_,_,_=self.index()
        x,y,cl,cr,ff=self.decompose(l,r)
        u,v,dl,dr,gg=self.decompose(a,b)
        ans=self.f.rect(x,y,u,v)
        for z,t in ff:
            for e in seq[z:t]: ans+=e.weight*self.count(e.key,a,b)
        for z,t in gg:
            for e in seq[z:t]: ans+=e.weight*self.count(e.key,cl,cr)
        return ans
    def audit(self):
        assert self.g==gram(self.blocks,1)
        assert all(len(b)<=2*self.s for b in self.blocks)
        for i in range(len(self.blocks)):
            for j in range(len(self.blocks)):
                assert self.f.rect(i,i+1,j,j+1)==self.g[i][j]

class ForkJoin:
    def __init__(self, cells, block_size=8, light_threshold=6, bits=None):
        if not cells: raise ValueError('nonempty fixed-length array required')
        self.n=len(cells); self.P=1<<(self.n-1).bit_length()
        self.s=block_size; self.t=light_threshold; self.bits=bits
        self.initial=tuple(cells)
        for x in cells: self.validate(x)
        self.roots=[make(list(cells)+[(0,0)]*(self.P-self.n),0,self.P)]
        self.edits=[None]; self.children=[[]]
        self.rebuild()
    def validate(self,cell):
        x,w=cell
        if not isinstance(x,int) or not isinstance(w,int): raise ValueError('integer cell')
        if self.bits is not None and not 0<=x<1<<self.bits: raise ValueError('key outside bit universe')
    def features(self,x):
        yield 'eq',(0,x)
        if self.bits is not None:
            for j in range(self.bits-1,-1,-1):
                yield ('L' if x>>j&1 else 'R'),(1,j,x>>(j+1))
    def nodes(self,i):
        p=self.P+i
        while p:
            yield p; p//=2
    def cover(self,l,r):
        if not 0<=l<=r<=self.n: raise IndexError((l,r))
        l+=self.P; r+=self.P; out=[]
        while l<r:
            if l&1: out.append(l); l+=1
            if r&1: r-=1; out.append(r)
            l//=2; r//=2
        return out
    def events(self,v,i,old,new):
        for node in self.nodes(i):
            for cell,sign in [(old,-1),(new,1)]:
                if cell is None: continue
                x,w=cell
                if not w: continue
                for channel,key in self.features(x):
                    yield (node,channel),Record((v,0),key,sign*w)
                    yield (node,channel),Record((v,1),key,-sign*w)
    def rebuild(self):
        self.markers=[]; stack=[(0,0)]
        while stack:
            v,z=stack.pop(); self.markers.append((v,z))
            if z==0:
                stack.append((v,1))
                stack.extend((c,0) for c in reversed(self.children[v]))
        order={m:i for i,m in enumerate(self.markers)}
        channels=('eq','L','R') if self.bits is not None else ('eq',)
        self.local={(node,c):[] for node in range(1,2*self.P) for c in channels}
        for i,cell in enumerate(self.initial):
            for seg,e in self.events(0,i,None,cell): self.local[seg].append(e)
        for v in range(1,len(self.edits)):
            _,i,old,new=self.edits[v]
            for seg,e in self.events(v,i,old,new): self.local[seg].append(e)
        seq=[]; self.sentinels={}
        for seg,es in self.local.items():
            es.sort(key=lambda e:order[e.marker])
            a,b=Record(None,None,0),Record(None,None,0)
            self.sentinels[seg]=(a,b); seq.extend([a,*es,b])
        self.tape=Tape(seq,self.s,self.t)
    def append_metadata(self,parent,i,cell):
        if not 0<=parent<len(self.roots) or not 0<=i<self.n: raise IndexError((parent,i))
        self.validate(cell); old=get(self.roots[parent],0,self.P,i)
        v=len(self.roots); self.roots.append(set_at(self.roots[parent],0,self.P,i,cell))
        self.edits.append((parent,i,old,cell)); self.children.append([]); self.children[parent].append(v)
        return v,old
    def assign(self,parent,i,cell):
        v,old=self.append_metadata(parent,i,cell)
        p=self.markers.index((parent,1)); self.markers[p:p]=[(v,0),(v,1)]
        order={m:i for i,m in enumerate(self.markers)}
        for seg,e in self.events(v,i,old,cell):
            es=self.local[seg]; k=bisect_right([order[x.marker] for x in es],order[e.marker])
            target=es[k] if k<len(es) else self.sentinels[seg][1]
            self.tape.insert_before(target,e); es.insert(k,e)
        return v
    def batch(self,edits):
        edits=list(edits); base=len(self.roots)
        for j,(p,i,c) in enumerate(edits):
            if not 0<=p<base+j or not 0<=i<self.n: raise IndexError((p,i))
            self.validate(c)
        for p,i,c in edits: self.append_metadata(p,i,c)
        self.rebuild(); return list(range(base,len(self.roots)))
    def pieces(self,v,l,r,channel):
        order={m:i for i,m in enumerate(self.markers)}; cutoff=order[(v,0)]
        out=[]
        for node in self.cover(l,r):
            seg=(node,channel); es=self.local[seg]; start,end=self.sentinels[seg]
            k=bisect_right([order[e.marker] for e in es],cutoff)
            stop=es[k] if k<len(es) else end
            out.append(self.tape.interval(start,stop))
        return out
    def join(self,v,l,r,u,a,b,dominance=False):
        if dominance and self.bits is None: raise ValueError('dominance not enabled')
        I=self.pieces(v,l,r,'L' if dominance else 'eq')
        J=self.pieces(u,a,b,'R' if dominance else 'eq')
        return sum(self.tape.join(x,y) for x in I for y in J)
    def pair_select(self,v,l,r,u,a,b,k,dominance=False):
        """1-based lexicographic rank, nonnegative weights only (caller contract)."""
        if k<1 or k>self.join(v,l,r,u,a,b,dominance): raise IndexError(k)
        lo,hi=l,r-1
        while lo<hi:
            mid=(lo+hi)//2
            if self.join(v,l,mid+1,u,a,b,dominance)>=k: hi=mid
            else: lo=mid+1
        i=lo; k-=self.join(v,l,i,u,a,b,dominance)
        lo,hi=a,b-1
        while lo<hi:
            mid=(lo+hi)//2
            if self.join(v,i,i+1,u,a,mid+1,dominance)>=k: hi=mid
            else: lo=mid+1
        return i,lo
