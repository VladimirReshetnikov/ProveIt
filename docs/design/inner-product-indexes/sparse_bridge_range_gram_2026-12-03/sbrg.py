"""Exact reference implementation of Sparse-Bridge Range Gram (SBRG).
The frozen oracle uses ordinary scans or explicit dyadic tables, NOT AF-F14.
The mark scheduler, sparse bridge trees, range correction, and selection are real.
All coordinates are 0-based; intervals are half-open; selection ranks are 1-based.
"""
from dataclasses import dataclass
from itertools import accumulate

@dataclass(frozen=True, slots=True)
class Node:
    total: int
    left: 'Node | None' = None
    right: 'Node | None' = None


def build(xs, l, r):
    if r-l == 1:
        return Node(xs[l])
    m = (l+r)//2
    a, b = build(xs,l,m), build(xs,m,r)
    return Node(a.total+b.total,a,b)


def get(t,l,r,i):
    if t is None: return 0
    if r-l == 1: return t.total
    m=(l+r)//2
    return get(t.left,l,m,i) if i<m else get(t.right,m,r,i)


def add(t,l,r,i,delta):
    if not delta: return t
    if r-l == 1:
        return Node((t.total if t else 0)+delta)
    m=(l+r)//2
    a,b=(t.left,t.right) if t else (None,None)
    if i<m: a=add(a,l,m,i,delta)
    else: b=add(b,m,r,i,delta)
    return Node((a.total if a else 0)+(b.total if b else 0),a,b)


def rangesum(t,l,r,ql,qr):
    if t is None or qr<=l or r<=ql: return 0
    if ql<=l and r<=qr: return t.total
    m=(l+r)//2
    return rangesum(t.left,l,m,ql,qr)+rangesum(t.right,m,r,ql,qr)


@dataclass(frozen=True, slots=True)
class Version:
    parent: int
    index: int
    delta: int
    root: Node


@dataclass(frozen=True, slots=True)
class Pair:
    a: int
    b: int
    tree: Node | None = None
    prefix: tuple | None = None


class Frozen:
    """Transparent substitute for the paper's static thin-product hierarchy."""
    def __init__(self, vectors, D, block, mode):
        self.z = tuple(vectors)
        self.D,self.block,self.mode = D,block,mode
        self.tables={}
        if mode=='table':
            def rec(l,r):
                if r-l < block: return
                self.tables[l,r]=tuple(tuple(sum(x[k]*y[k] for k in range(l,r))
                                               for y in self.z) for x in self.z)
                if r-l>block:
                    m=(l+r)//2;rec(l,m);rec(m,r)
            rec(0,D)
        elif mode!='scan': raise ValueError('oracle must be scan or table')

    def product(self,a,b,ql,qr):
        x,y=self.z[a],self.z[b]
        def rec(l,r):
            if qr<=l or r<=ql: return 0
            if ql<=l and r<=qr and (l,r) in self.tables:
                return self.tables[l,r][a][b]
            if r-l<=self.block or self.mode=='scan':
                return sum(x[k]*y[k] for k in range(max(l,ql),min(r,qr)))
            m=(l+r)//2
            return rec(l,m)+rec(m,r)
        return rec(0,self.D)


class SBRG:
    def __init__(self, values, h, block, freeze_after, capacity=10**9, oracle='scan', bridge='tree'):
        self.n=len(values)
        if not self.n or h<1 or block<1 or freeze_after<1 or capacity<1:
            raise ValueError('invalid size or tuning parameter')
        self.D=1<<(self.n-1).bit_length()
        if block>self.D or block&(block-1): raise ValueError('block must be dyadic')
        self.h,self.block,self.K,self.capacity=h,block,freeze_after,capacity
        self.mode=oracle
        if bridge not in ('tree','block'): raise ValueError('bridge mode')
        self.bridge=bridge
        z=tuple(values)+(0,)*(self.D-self.n)
        self.versions=[Version(-1,-1,0,build(z,0,self.D))]
        self.marks={0:0};self.z=[z];self.norm=[self._prefix(z)]
        self.sealed=1;self.frozen=Frozen(self.z,self.D,block,oracle)
        self.rows={};self.certificates=[];self.freezes=0
        self.bridge_point_adds=0;self.promotions=0

    @staticmethod
    def _prefix(z): return (0,*accumulate(x*x for x in z))

    def _check_v(self,v):
        if not 0<=v<len(self.versions): raise IndexError('version')

    def _check_range(self,l,r):
        if not 0<=l<=r<=self.n: raise IndexError('range')

    def get(self,v,i):
        self._check_v(v)
        if not 0<=i<self.n: raise IndexError('coordinate')
        return get(self.versions[v].root,0,self.D,i)

    def _path(self,v):
        path=[]
        while v not in self.marks:
            path.append(v);v=self.versions[v].parent
        return self.marks[v],path

    def _residual(self,path):
        d={}
        for v in path:
            e=self.versions[v];d[e.index]=d.get(e.index,0)+e.delta
        return {k:x for k,x in d.items() if x}

    def _pair(self,a,b):
        if a<b: a,b=b,a
        if a<self.sealed: return Pair(a,b)
        return self.rows[a][b]

    def _product(self,a,b,l,r):
        p=self._pair(a,b)
        if self.bridge=='tree':
            return self.frozen.product(p.a,p.b,l,r)+rangesum(p.tree,0,self.D,l,r)
        # Boundary fragments use actual landmark vectors; only whole bottom
        # blocks need the anchor and its correction prefix.
        bsize=self.block;left=(l+bsize-1)//bsize*bsize;right=r//bsize*bsize
        z,w=self.z[a],self.z[b]
        if left>=right: return sum(z[i]*w[i] for i in range(l,r))
        correction=0 if p.prefix is None else p.prefix[right//bsize]-p.prefix[left//bsize]
        return (self.frozen.product(p.a,p.b,left,right)+correction
                +sum(z[i]*w[i] for i in range(l,left))
                +sum(z[i]*w[i] for i in range(right,r)))

    def _extend(self,base,changes):
        if self.bridge=='tree':
            root=base.tree
            for k,d in changes:
                root=add(root,0,self.D,k,d);self.bridge_point_adds+=bool(d)
            return Pair(base.a,base.b,root)
        B=self.D//self.block
        sums=([0]*B if base.prefix is None else
              [base.prefix[i+1]-base.prefix[i] for i in range(B)])
        for k,d in changes:
            sums[k//self.block]+=d;self.bridge_point_adds+=bool(d)
        return Pair(base.a,base.b,None,(0,*accumulate(sums)))

    def _promote(self,p,a,path_from_p,charged):
        assert p not in self.marks and len(path_from_p)==self.h
        delta=self._residual(path_from_p)
        old=self.z[a];new=list(old)
        for k,x in delta.items(): new[k]+=x
        new=tuple(new); t=len(self.z)
        row=[]
        for j in range(t):
            base=self._pair(a,j)
            row.append(self._extend(base,((k,x*self.z[j][k]) for k,x in delta.items())))
        base=self._pair(a,a)
        row.append(self._extend(base,((k,new[k]**2-old[k]**2) for k in delta)))
        self.rows[t]=row;self.marks[p]=t;self.z.append(new);self.norm.append(self._prefix(new))
        self.promotions+=1;self.certificates.append(set(charged))
        if len(self.z)-self.sealed>=self.K:
            self.frozen=Frozen(self.z,self.D,self.block,self.mode)
            self.sealed=len(self.z);self.rows.clear();self.freezes+=1

    def set(self,v,i,value):
        if len(self.versions)>=self.capacity: raise OverflowError('capacity')
        delta=value-self.get(v,i)
        root=add(self.versions[v].root,0,self.D,i,delta)
        w=len(self.versions);self.versions.append(Version(v,i,delta,root))
        a,path=self._path(w)
        assert len(path)<=2*self.h
        if len(path)==2*self.h:
            self._promote(path[self.h],a,path[self.h:],path[:self.h])
        return w

    def _correction(self,u,v,square=False):
        self._check_v(u);self._check_v(v)
        a,pu=self._path(u);b,pv=self._path(v)
        du,dv=self._residual(pu),self._residual(pv)
        z,w=self.z[a],self.z[b]
        corr={}
        for k in du.keys()|dv.keys():
            x,y=z[k],w[k];xx,yy=x+du.get(k,0),y+dv.get(k,0)
            c=((xx-yy)**2-(x-y)**2) if square else xx*yy-x*y
            if c: corr[k]=c
        return a,b,du,dv,corr

    def inner(self,u,v,l,r):
        self._check_range(l,r)
        a,b,_,_,c=self._correction(u,v)
        return self._product(a,b,l,r)+sum(x for k,x in c.items() if l<=k<r)

    def _base_square(self,a,b,l,r):
        return (self.norm[a][r]-self.norm[a][l]+self.norm[b][r]-self.norm[b][l]
                -2*self._product(a,b,l,r))

    def distance2(self,u,v,l,r):
        self._check_range(l,r)
        a,b,_,_,c=self._correction(u,v,True)
        return self._base_square(a,b,l,r)+sum(x for k,x in c.items() if l<=k<r)

    def select(self,u,v,l,r,k):
        """Index of the k-th unit of squared-difference mass; None if absent.
        For binary vectors this is the k-th mismatch. Python sorts corrections
        by comparison; the paper uses two-pass radix sort at h=Theta(sqrt(D)).
        """
        from bisect import bisect_left
        self._check_range(l,r)
        if k<1: raise ValueError('rank must be positive')
        a,b,du,dv,c=self._correction(u,v,True)
        ix=sorted(c);ps=(0,*accumulate(c[i] for i in ix))
        def mass(x,y):
            return self._base_square(a,b,x,y)+ps[bisect_left(ix,y)]-ps[bisect_left(ix,x)]
        if k>mass(l,r): return None
        k+=mass(0,l)
        lo,hi=0,self.D
        while hi-lo>self.block:
            m=(lo+hi)//2;s=mass(lo,m)
            if k<=s: hi=m
            else: k-=s;lo=m
        for i in range(lo,hi):
            k-=(self.z[a][i]+du.get(i,0)-self.z[b][i]-dv.get(i,0))**2
            if k<=0:
                assert l<=i<r
                return i
        raise AssertionError('mass invariant')

    def audit(self):
        """Slow exhaustive checks on current internal structure, for tests."""
        charged=set()
        for c in self.certificates:
            assert len(c)==self.h and not (charged & c)
            charged |= c
        assert self.promotions<= (len(self.versions)-1)//self.h
        for v in range(len(self.versions)):
            a,path=self._path(v);assert len(path)<2*self.h
            delta=self._residual(path)
            assert all(self.get(v,i)==self.z[a][i]+delta.get(i,0) for i in range(self.n))
        for a,z in enumerate(self.z):
            for b,w in enumerate(self.z[:a+1]):
                for i in range(self.D):
                    assert self._product(a,b,i,i+1)==z[i]*w[i]
                for i in range(0,self.D,self.block):
                    assert self._product(a,b,i,i+self.block)==sum(z[k]*w[k] for k in range(i,i+self.block))
