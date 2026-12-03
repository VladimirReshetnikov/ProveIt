"""Exact reference implementation of OrbitRope/OrbitPatch.

The grid backend below explicitly stores small pair-prefix tables; it is NOT
an implementation of AF-F14 or AF-F16. Substitute the thin-product backend
at the PrefixOracle interface to obtain the paper's conditional bounds.
All numeric values are elements of Z/mod. Nodes and views are immutable.
"""
from dataclasses import dataclass
from typing import Optional

class Atlas:
    def __init__(self, rows, mod, B, explicit=True):
        assert rows and rows[0] and mod>=2
        self.rows=tuple(tuple(v%mod for v in r) for r in rows)
        self.D=len(rows[0]); self.N=len(rows); self.mod=mod; self.B=B
        assert all(len(r)==self.D for r in rows) and 1<=B<=self.D
        self.grid=tuple(sorted(set(range(0,self.D+1,B))|{self.D}))
        self.sums=[]; self.squares=[]
        for row in self.rows:
            p=[0]; z=[0]
            for v in row:
                p.append((p[-1]+v)%mod); z.append((z[-1]+v*v)%mod)
            self.sums.append(tuple(p)); self.squares.append(tuple(z))
        self.explicit=explicit; self.table={}; self.calls=0; self.scanned=0
        if explicit:
            for i in range(self.N):
                for j in range(self.N):
                    for sig in (-1,1):
                        for h in range(self.D):
                            val=0
                            for t in range(self.D):
                                val=(val+self.rows[i][t]*self.rows[j][(sig*t+h)%self.D])%mod
                                if (t+1)%B==0 or t+1==self.D:
                                    self.table[i,j,sig,h,t+1]=val
    def reset(self): self.calls=self.scanned=0
    def prefix(self,i,j,sig,h,u):
        if u==0:return 0
        self.calls+=1
        if self.explicit:return self.table[i,j,sig,h,u]
        return sum(self.rows[i][t]*self.rows[j][(sig*t+h)%self.D] for t in range(u))%self.mod
    def pieces(self,start,step,n):
        """At most two ascending physical intervals with the same set of positions."""
        if not n:return ()
        s=(start if step==1 else start-n+1)%self.D
        z=min(self.D,s+n)
        return ((s,z),) if z-s==n else ((s,z),(0,n-(z-s)))
    def unary(self,i,start,step,n,power=1):
        arr=(self.sums if power==1 else self.squares)[i]
        return sum(arr[r]-arr[l] for l,r in self.pieces(start,step,n))%self.mod
    def scan(self,i,j,sig,h,l,r):
        self.scanned+=r-l
        return sum(self.rows[i][t]*self.rows[j][(sig*t+h)%self.D] for t in range(l,r))%self.mod
    def ordinary(self,i,j,sig,h,l,r):
        if l==r:return 0
        u=min(self.D,((l+self.B-1)//self.B)*self.B)
        v=self.D if r==self.D else (r//self.B)*self.B
        if u>=v:return self.scan(i,j,sig,h,l,r)
        return (self.prefix(i,j,sig,h,v)-self.prefix(i,j,sig,h,u)
                +self.scan(i,j,sig,h,l,u)+self.scan(i,j,sig,h,v,r))%self.mod
    def product(self,i,a,e,j,b,f,n):
        if not n:return 0
        D=self.D; sig=e*f; h=(b-sig*a)%D
        if n==D:return self.prefix(i,j,sig,h,D)
        s=(a if e==1 else a-n+1)%D
        # A nearly-full arc can use one complete correlation minus its complement.
        if D-n<min(n, self.B):
            return (self.prefix(i,j,sig,h,D)-sum(self.scan(i,j,sig,h,l,r)
                    for l,r in self.pieces((s+n)%D,1,D-n)))%self.mod
        return sum(self.ordinary(i,j,sig,h,l,r) for l,r in self.pieces(a,e,n))%self.mod

@dataclass(frozen=True,slots=True)
class Fragment:
    row:int; start:int; step:int; n:int; a:int=1; b:int=0; touched:bool=False
    def clip(self,k,n,D):return Fragment(self.row,(self.start+self.step*k)%D,self.step,n,self.a,self.b,self.touched)

@dataclass(frozen=True,slots=True)
class Core:
    n:int; h:int; s:int; z:int
    leaf:Optional[Fragment]=None
    left:Optional['View']=None
    right:Optional['View']=None

@dataclass(frozen=True,slots=True)
class View:
    core:Core; a:int=1; b:int=0; rev:bool=False
    @property
    def n(self):return self.core.n
    @property
    def h(self):return self.core.h

class Rope:
    def __init__(self,atlas,max_length=None):self.A=atlas;self.D=atlas.D;self.mod=atlas.mod;self.limit=max_length or atlas.D;self.nodes=0;self.views=0
    def view(self,c,a=1,b=0,rev=False):
        self.views+=1;return View(c,a%self.mod,b%self.mod,rev)
    def leaf(self,row,start,step,n,a=1,b=0,touched=False):
        if n==0:return None
        assert 0<n<=self.D and step in (-1,1)
        start%=self.D; f=Fragment(row,start,step,n,touched=touched)
        self.nodes+=1
        c=Core(n,1,self.A.unary(row,start,step,n),self.A.unary(row,start,step,n,2),leaf=f)
        return self.view(c,a,b)
    def base(self,i):return self.leaf(i,0,1,self.D)
    def text(self,blocks):
        """Build a long rope from (dictionary row, actual block length) pairs."""
        blocks=tuple(blocks)
        def build(l,r):
            if l==r:return None
            if l+1==r:return self.leaf(blocks[l][0],0,1,blocks[l][1])
            mid=(l+r)//2
            return self.branch(build(l,mid),build(mid,r))
        return build(0,len(blocks))
    def tag(self,x,a=1,b=0,rev=False):
        if x is None:return None
        return self.view(x.core,a*x.a,a*x.b+b,x.rev^rev)
    def moments(self,x):
        if x is None:return 0,0
        a,b,c=x.a,x.b,x.core;m=self.mod
        return (a*c.s+b*c.n)%m,(a*a*c.z+2*a*b*c.s+b*b*c.n)%m
    def children(self,x):
        c=x.core;assert c.leaf is None
        l,r=(c.right,c.left) if x.rev else (c.left,c.right)
        return self.tag(l,x.a,x.b,x.rev),self.tag(r,x.a,x.b,x.rev)
    def frag(self,x):
        f=x.core.leaf;assert f is not None
        s=(f.start+f.step*(f.n-1))%self.D if x.rev else f.start
        return Fragment(f.row,s,-f.step if x.rev else f.step,f.n,x.a,x.b,f.touched)
    def branch(self,l,r):
        assert l and r and l.n+r.n<=self.limit
        s,z=self.moments(l);t,w=self.moments(r);self.nodes+=1
        return self.view(Core(l.n+r.n,1+max(l.h,r.h),(s+t)%self.mod,(z+w)%self.mod,left=l,right=r))
    def balance(self,l,r):
        if abs(l.h-r.h)<=1:return self.branch(l,r)
        assert abs(l.h-r.h)==2
        if l.h>r.h:
            a,b=self.children(l)
            if a.h>=b.h:return self.branch(a,self.branch(b,r))
            c,d=self.children(b);return self.branch(self.branch(a,c),self.branch(d,r))
        a,b=self.children(r)
        if b.h>=a.h:return self.branch(self.branch(l,a),b)
        c,d=self.children(a);return self.branch(self.branch(l,c),self.branch(d,b))
    def join(self,l,r):
        if l is None:return r
        if r is None:return l
        if abs(l.h-r.h)<=1:return self.branch(l,r)
        if l.h>r.h:
            a,b=self.children(l);return self.balance(a,self.join(b,r))
        a,b=self.children(r);return self.balance(self.join(l,a),b)
    def split(self,x,k):
        if x is None:assert k==0;return None,None
        assert 0<=k<=x.n
        if k==0:return None,x
        if k==x.n:return x,None
        if x.core.leaf is not None:
            f=self.frag(x)
            return (self.leaf(f.row,f.start,f.step,k,f.a,f.b,f.touched),
                    self.leaf(f.row,f.start+f.step*k,f.step,f.n-k,f.a,f.b,f.touched))
        l,r=self.children(x)
        if k<l.n:
            a,b=self.split(l,k);return a,self.join(b,r)
        if k==l.n:return l,r
        a,b=self.split(r,k-l.n);return self.join(l,a),b
    def cut(self,x,l,n):
        assert 0<=l<=x.n and 0<=n<=x.n-l
        _,r=self.split(x,l);a,_=self.split(r,n);return a
    def replace(self,x,l,n,z):
        assert 0<=l<=x.n and 0<=n<=x.n-l and (z.n if z else 0)==n
        if not n:return x
        a,b=self.split(x,l);_,c=self.split(b,n);return self.join(self.join(a,z),c)
    def set(self,x,k,v,touched=False):return self.replace(x,k,1,self.leaf(0,0,1,1,0,v,touched))
    def paint(self,x,l,n,i,start,step=1,a=1,b=0):return self.replace(x,l,n,self.leaf(i,start,step,n,a,b))
    def affine(self,x,l,n,a,b):return self.replace(x,l,n,self.tag(self.cut(x,l,n),a,b))
    def reverse(self,x,l,n):return self.replace(x,l,n,self.tag(self.cut(x,l,n),rev=True))
    def copy(self,x,l,y,r,n,rev=False):return self.replace(x,l,n,self.tag(self.cut(y,r,n),rev=rev))
    def rotate(self,x,k):
        k%=x.n;a,b=self.split(x,k);return self.join(b,a)
    def iter_frag(self,x,l,n):
        if not n:return
        assert x and 0<=l<=x.n-n
        if x.core.leaf is not None:
            yield self.frag(x).clip(l,n,self.D);return
        a,b=self.children(x)
        u=max(0,min(n,a.n-l))
        if u:yield from self.iter_frag(a,l,u)
        if u<n:yield from self.iter_frag(b,max(0,l-a.n),n-u)
    def range_moments(self,x,l,n):
        if not n:return 0,0
        assert x and 0<=l<=x.n-n
        if l==0 and n==x.n:return self.moments(x)
        if x.core.leaf is not None:
            f=self.frag(x).clip(l,n,self.D);s=self.A.unary(f.row,f.start,f.step,n);z=self.A.unary(f.row,f.start,f.step,n,2)
            return (f.a*s+f.b*n)%self.mod,(f.a*f.a*z+2*f.a*f.b*s+f.b*f.b*n)%self.mod
        a,b=self.children(x);u=max(0,min(n,a.n-l))
        s,z=self.range_moments(a,l,u);t,w=self.range_moments(b,max(0,l-a.n),n-u)
        return (s+t)%self.mod,(z+w)%self.mod
    def get(self,x,k):
        f=next(self.iter_frag(x,k,1));return self.value(f,0)
    def value(self,f,t):return (f.a*self.A.rows[f.row][(f.start+f.step*t)%self.D]+f.b)%self.mod
    def flatten(self,x):return [self.value(f,t) for f in self.iter_frag(x,0,x.n) for t in range(f.n)]
    def fprod(self,x,y):
        assert x.n==y.n
        n=x.n;A=self.A
        p=A.product(x.row,x.start,x.step,y.row,y.start,y.step,n) if x.a and y.a else 0
        return (x.a*y.a*p+x.a*y.b*A.unary(x.row,x.start,x.step,n)
                +x.b*y.a*A.unary(y.row,y.start,y.step,n)+x.b*y.b*n)%self.mod
    def dot(self,x,l,y,r,n,rev_y=False):
        assert 0<=l<=x.n-n and 0<=r<=y.n-n and n>=0
        if not n:return 0
        if rev_y:y=self.tag(y,rev=True);r=y.n-r-n
        X=iter(self.iter_frag(x,l,n));Y=iter(self.iter_frag(y,r,n));a=next(X);b=next(Y);i=j=total=0
        left=n
        while left:
            k=min(a.n-i,b.n-j)
            total+=self.fprod(a.clip(i,k,self.D),b.clip(j,k,self.D));left-=k;i+=k;j+=k
            if left and i==a.n:a=next(X);i=0
            if left and j==b.n:b=next(Y);j=0
        return total%self.mod
    def check(self,x):
        if x is None:return
        c=x.core
        if c.leaf is not None:assert c.h==1 and c.leaf.n==c.n
        else:
            l,r=c.left,c.right;assert c.n==l.n+r.n and abs(l.h-r.h)<=1 and c.h==max(l.h,r.h)+1
            self.check(l);self.check(r)
        v=self.flatten(x);assert self.moments(x)==(sum(v)%self.mod,sum(t*t for t in v)%self.mod)

@dataclass(frozen=True,slots=True)
class Patch:
    root:View; row:int; a:int; b:int; start:int=0; step:int=1

class OrbitPatch:
    """Sparse-point-edit specialization; physical rope stays in anchor coordinates."""
    def __init__(self,rope):self.R=rope;self.D=rope.D;self.mod=rope.mod
    def base(self,i):return Patch(self.R.base(i),i,1,0)
    def at(self,p,t):return (p.start+p.step*t)%self.D
    def anchor(self,p,t):return (p.a*self.R.A.rows[p.row][self.at(p,t)]+p.b)%self.mod
    def get(self,p,t):return self.R.get(p.root,self.at(p,t))
    def set(self,p,t,z):return Patch(self.R.set(p.root,self.at(p,t),z,True),p.row,p.a,p.b,p.start,p.step)
    def affine(self,p,a,b):return Patch(self.R.tag(p.root,a,b),p.row,a*p.a%self.mod,(a*p.b+b)%self.mod,p.start,p.step)
    def rotate(self,p,k):return Patch(p.root,p.row,p.a,p.b,self.at(p,k),p.step)
    def reverse(self,p):return Patch(p.root,p.row,p.a,p.b,self.at(p,self.D-1),-p.step)
    def to_rope(self,p):
        if p.step==1:return self.R.rotate(p.root,p.start)
        return self.R.rotate(self.R.tag(p.root,rev=True),self.D-1-p.start)
    def exceptions(self,p,l,n):
        """Return (relative offset, actual-minus-anchor) in logical order."""
        if not n:return
        s=self.at(p,l);D=self.D
        # Iterate in a view of the physical array in ascending or descending order.
        v=p.root if p.step==1 else self.R.tag(p.root,rev=True)
        t=s if p.step==1 else D-1-s
        k=min(n,D-t);off=0
        for u,w in ((t,k),(0,n-k)):
            for f in self.R.iter_frag(v,u,w):
                if f.touched:
                    assert f.n==1
                    yield off,(self.R.value(f,0)-self.anchor(p,l+off))%self.mod
                off+=f.n
    def dot(self,p,l,q,r,n):
        assert 0<=l<=self.D-n and 0<=r<=self.D-n and n>=0
        f=Fragment(p.row,self.at(p,l),p.step,n,p.a,p.b)
        g=Fragment(q.row,self.at(q,r),q.step,n,q.a,q.b)
        if not n:return 0
        total=self.R.fprod(f,g)
        X=iter(self.exceptions(p,l,n));Y=iter(self.exceptions(q,r,n));x=next(X,None);y=next(Y,None)
        while x is not None or y is not None:
            t=min(x[0] if x is not None else n,y[0] if y is not None else n)
            dx=dy=0
            if x is not None and x[0]==t:dx=x[1];x=next(X,None)
            if y is not None and y[0]==t:dy=y[1];y=next(Y,None)
            total+=dx*self.anchor(q,r+t)+dy*self.anchor(p,l+t)+dx*dy
        return total%self.mod
