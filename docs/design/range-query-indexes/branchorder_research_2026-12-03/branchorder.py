"""Exact reference implementation of BranchOrder (classical product backend).
Zero-based half-open intervals, immutable version roots, integer keys/weights.
Python dict interning is exact but has expected-time dictionary lookup.
"""
from dataclasses import dataclass
from itertools import groupby

@dataclass(frozen=True, slots=True)
class Rank:
    total: int
    left: object = None
    right: object = None

def total(t): return 0 if t is None else t.total

def rnode(a,b):
    return None if a is None and b is None else Rank(total(a)+total(b),a,b)

def radd(t,lo,hi,x,d):
    if not d: return t
    if hi-lo==1:
        v=total(t)+d
        return Rank(v) if v else None
    m=(lo+hi)//2
    a,b=(t.left,t.right) if t else (None,None)
    if x<m: a=radd(a,lo,m,x,d)
    else: b=radd(b,m,hi,x,d)
    return rnode(a,b)

def rmerge(a,b,lo,hi):
    if a is None: return b
    if b is None: return a
    if hi-lo==1:
        v=a.total+b.total
        return Rank(v) if v else None
    m=(lo+hi)//2
    return rnode(rmerge(a.left,b.left,lo,m),rmerge(a.right,b.right,m,hi))

def rprefix(t,lo,hi,x):
    if t is None or x<=lo: return 0
    if hi<=x: return t.total
    m=(lo+hi)//2
    return rprefix(t.left,lo,m,x)+rprefix(t.right,m,hi,x)

@dataclass(frozen=True, slots=True, eq=False)
class Pos:
    uid: int
    h: int
    rank: object
    left: object=None
    right: object=None
    rec: object=None

class Arena:
    def __init__(self,U):
        self.U=1<<(max(1,U)-1).bit_length(); self.cache={}
    def leaf(self,rec):
        key=('leaf',rec)
        if key not in self.cache:
            r=None if rec is None else radd(None,0,self.U,*rec)
            self.cache[key]=Pos(len(self.cache),0,r,rec=rec)
        return self.cache[key]
    def join(self,a,b,rank=None,known=False):
        key=(a.h+1,a.uid,b.uid)
        if key not in self.cache:
            if not known: rank=rmerge(a.rank,b.rank,0,self.U)
            self.cache[key]=Pos(len(self.cache),a.h+1,rank,a,b)
        return self.cache[key]
    def build(self,arr):
        N=1<<(len(arr)-1).bit_length()
        layer=[self.leaf(r) for r in arr]+[self.leaf(None)]*(N-len(arr))
        while len(layer)>1: layer=[self.join(a,b) for a,b in zip(layer[::2],layer[1::2])]
        return layer[0]
    def get(self,t,i):
        while t.h:
            h=1<<(t.h-1)
            if i<h:t=t.left
            else:i-=h;t=t.right
        return t.rec
    def set(self,t,i,rec):
        old=self.get(t,i)
        if old==rec:return t
        def go(t,i):
            if not t.h:return self.leaf(rec)
            m=1<<(t.h-1); a,b=t.left,t.right
            if i<m:a=go(a,i)
            else:b=go(b,i-m)
            key=(t.h,a.uid,b.uid)
            if key in self.cache:return self.cache[key]
            r=radd(t.rank,0,self.U,old[0],-old[1]);r=radd(r,0,self.U,*rec)
            return self.join(a,b,r,True)
        return go(t,i)
    def prefix(self,t,I,x):
        l,r=I
        def go(t,lo,hi):
            if hi<=l or r<=lo:return 0
            if l<=lo and hi<=r:return rprefix(t.rank,0,self.U,x)
            m=(lo+hi)//2
            return go(t.left,lo,m)+go(t.right,m,hi)
        return go(t,0,1<<t.h)
    def high(self,t,I,x):return self.prefix(t,I,self.U)-self.prefix(t,I,x+1)
    def materialize(self,t):
        def go(t):
            if not t.h:
                if t.rec is not None:yield t.rec
            else:
                yield from go(t.left);yield from go(t.right)
        return list(go(t))
    def diff(self,a,b,I):
        l,r=I
        def go(a,b,lo,hi):
            if a is b or hi<=l or r<=lo:return
            if hi-lo==1:
                yield lo,a.rec,b.rec;return
            m=(lo+hi)//2
            yield from go(a.left,b.left,lo,m);yield from go(a.right,b.right,m,hi)
        yield from go(a,b,0,1<<a.h)

ZERO=(0,0)
def plus(a,b):return a[0]+b[0],a[1]+b[1]
@dataclass(frozen=True, slots=True)
class Inner:
    value: tuple
    left: object=None
    right: object=None
@dataclass(frozen=True, slots=True)
class Outer:
    inner: Inner
    left: object=None
    right: object=None

def ibuild(row,lo,hi):
    if hi-lo==1:return Inner(row[lo])
    m=(lo+hi)//2;a=ibuild(row,lo,m);b=ibuild(row,m,hi)
    return Inner(plus(a.value,b.value),a,b)
def imerge(a,b):
    if a.left is None:return Inner(plus(a.value,b.value))
    return Inner(plus(a.value,b.value),imerge(a.left,b.left),imerge(a.right,b.right))
def iadd(t,lo,hi,j,d):
    if hi-lo==1:return Inner(plus(t.value,d))
    m=(lo+hi)//2;a,b=t.left,t.right
    if j<m:a=iadd(a,lo,m,j,d)
    else:b=iadd(b,m,hi,j,d)
    return Inner(plus(a.value,b.value),a,b)
def isum(t,lo,hi,l,r):
    if hi<=l or r<=lo:return ZERO
    if l<=lo and hi<=r:return t.value
    m=(lo+hi)//2;return plus(isum(t.left,lo,m,l,r),isum(t.right,m,hi,l,r))
def obuild(rows,lo,hi,K):
    if hi-lo==1:return Outer(ibuild(rows[lo],0,K))
    m=(lo+hi)//2;a=obuild(rows,lo,m,K);b=obuild(rows,m,hi,K)
    return Outer(imerge(a.inner,b.inner),a,b)
def oadd(t,lo,hi,i,j,d,K):
    if d==ZERO:return t
    inner=iadd(t.inner,0,K,j,d)
    if hi-lo==1:return Outer(inner)
    m=(lo+hi)//2;a,b=t.left,t.right
    if i<m:a=oadd(a,lo,m,i,j,d,K)
    else:b=oadd(b,m,hi,i,j,d,K)
    return Outer(inner,a,b)
def osum(t,lo,hi,I,J,K):
    l,r=I
    if l>=r or J[0]>=J[1] or hi<=l or r<=lo:return ZERO
    if l<=lo and hi<=r:return isum(t.inner,0,K,*J)
    m=(lo+hi)//2;return plus(osum(t.left,lo,m,I,J,K),osum(t.right,m,hi,I,J,K))
def table_rows(t):
    def ir(t):
        if t.left is None:yield t.value
        else:yield from ir(t.left);yield from ir(t.right)
    if t.left is None:yield list(ir(t.inner))
    else:yield from table_rows(t.left);yield from table_rows(t.right)

def buckets(records,s):
    """records=(position,key,weight); equal keys never split."""
    groups=[list(g) for _,g in groupby(sorted(records,key=lambda r:r[1]),key=lambda r:r[1])]
    out=[];cur=[]
    for g in groups:
        if len(g)>s:
            if cur:out.append((cur,False));cur=[]
            out.append((g,True))
        else:
            if len(cur)+len(g)>s:out.append((cur,False));cur=[]
            cur.extend(g)
    if cur:out.append((cur,False))
    return {r[1]:h for h,(g,_) in enumerate(out) for r in g},out

def hist(records,mapping,K,D,b):
    H=[[0]*D for _ in range(K)]
    for i,a,w in records:H[i//b][mapping[a]]+=w
    return H

def prefixes(H):
    P=[]
    for row in H:
        a=0;r=[]
        for x in row:r.append(a);a+=x
        P.append(r)
    return P

def product(X,P):
    return [[sum(a*b for a,b in zip(x,p)) for p in P] for x in X]

def records(arr):return [(i,a,w) for i,(a,w) in enumerate(arr)]

def static_matrix(arr,b,K,s):
    R=records(arr);mp,groups=buckets(R,s);D=len(groups)
    F=hist(R,mp,K,D,b);B=product(F,prefixes(F))
    for group,big in groups:
        if not big:
            for i,a,w in group:
                for j,c,z in group:
                    if a>c:B[i//b][j//b]+=w*z
    return B

def patch_matrix(B,old,new,edits,b,K,s):
    R,S=records(old),records(new);delta=[]
    for i in edits:
        a,w=old[i];c,z=new[i];delta.extend([(i,a,-w),(i,c,z)])
    mp,groups=buckets(R+S,s);D=len(groups)
    F=hist(R,mp,K,D,b);G=hist(S,mp,K,D,b);H=hist(delta,mp,K,D,b)
    P=product(H,prefixes(F));Q=product(G,prefixes(H))
    ans=[[B[i][j]+P[i][j]+Q[i][j] for j in range(K)] for i in range(K)]
    dr=[[] for _ in groups];rr=[[] for _ in groups];ss=[[] for _ in groups]
    for seq,by in ((delta,dr),(R,rr),(S,ss)):
        for r in seq:by[mp[r[1]]].append(r)
    for h,(_,big) in enumerate(groups):
        if big:continue
        for i,a,w in dr[h]:
            for j,c,z in rr[h]:
                if a>c:ans[i//b][j//b]+=w*z
            for j,c,z in ss[h]:
                if c>a:ans[j//b][i//b]+=z*w
    return ans

def inversion(arr):
    keys={x:i+1 for i,x in enumerate(sorted({a for a,w in arr}))};fw=[0]*(len(keys)+1);s=ans=0
    for a,w in arr:
        i=keys[a];j=i;v=0
        while j:v+=fw[j];j-=j&-j
        ans+=w*(s-v);s+=w
        while i<len(fw):fw[i]+=w;i+=i&-i
    return ans

@dataclass(frozen=True, slots=True)
class Version:
    pos: Pos
    table: Outer

class BranchOrder:
    def __init__(self,arr,U,block=None,bucket=None):
        from math import isqrt
        if not arr or U<1:raise ValueError('nonempty array and positive universe required')
        self.n=len(arr);self.U=U;self.b=block or (isqrt(self.n-1)+1);self.K=(self.n+self.b-1)//self.b
        self.s=bucket or self.b;self.scan_threshold=self.b;self.a=Arena(U)
        if self.b<=0 or self.s<=0:raise ValueError('positive scales required')
        arr=[self.validate(r) for r in arr]
        self.root=Version(self.a.build(arr),self.table(static_matrix(arr,self.b,self.K,self.s),arr))
    def validate(self,r):
        a,w=r
        if not isinstance(a,int) or not isinstance(w,int) or not 0<=a<self.U:raise ValueError('bad record')
        return a,w
    def interval(self,I):
        l,r=I
        if not 0<=l<=r<=self.n:raise ValueError('bad interval')
    def block(self,p):return p*self.b,min(self.n,(p+1)*self.b)
    def table(self,B,arr):
        diag=[inversion(arr[s:t]) for s,t in map(self.block,range(self.K))]
        rows=[[(B[i][j],B[i][j] if i<j else diag[i] if i==j else 0) for j in range(self.K)] for i in range(self.K)]
        return obuild(rows,0,self.K,self.K)
    def core(self,I):
        l,r=I;p=(l+self.b-1)//self.b;q=r//self.b
        if r==self.n:q=self.K
        if p>=q:return (0,0),(l,l),range(l,r)
        L=p*self.b;R=min(self.n,q*self.b)
        from itertools import chain
        return (p,q),(L,R),chain(range(l,L),range(R,r))
    def greater_same(self,v,I,J):
        C,ic,fr=self.core(I);D,jc,gr=self.core(J)
        z=osum(v.table,0,self.K,C,D,self.K)[0]
        for i in fr:
            a,w=self.a.get(v.pos,i);z+=w*self.a.prefix(v.pos,J,a)
        for j in gr:
            a,w=self.a.get(v.pos,j);z+=w*self.a.high(v.pos,ic,a)
        return z
    def greater(self,u,v,I,J):
        self.interval(I);self.interval(J)
        if I[0]==I[1] or J[0]==J[1]:return 0
        ni,nj=I[1]-I[0],J[1]-J[0]
        # For short intervals, a direct scan attains the optional scan cap.
        if min(ni,nj)<=self.scan_threshold:
            if ni<=nj:
                return sum(w*self.a.prefix(v.pos,J,a) for a,w in (self.a.get(u.pos,i) for i in range(*I)))
            return sum(w*self.a.high(u.pos,I,a) for a,w in (self.a.get(v.pos,j) for j in range(*J)))
        if u.pos is v.pos:return self.greater_same(u,I,J)
        it=[iter(self.a.diff(u.pos,v.pos,I)),iter(self.a.diff(u.pos,v.pos,J))];seen=[[],[]]
        while True:
            for s in (0,1):
                try:seen[s].append(next(it[s]))
                except StopIteration:
                    if s==1:
                        z=self.greater_same(u,I,J)
                        for _,(a,w),(c,h) in seen[1]:z+=h*self.a.high(u.pos,I,c)-w*self.a.high(u.pos,I,a)
                    else:
                        z=self.greater_same(v,I,J)
                        for _,(a,w),(c,h) in seen[0]:z+=w*self.a.prefix(v.pos,J,a)-h*self.a.prefix(v.pos,J,c)
                    return z
    def equal(self,u,v,I,J):
        return self.a.prefix(u.pos,I,self.a.U)*self.a.prefix(v.pos,J,self.a.U)-self.greater(u,v,I,J)-self.greater(v,u,J,I)
    def inv(self,v,I):
        self.interval(I);C,ic,fr=self.core(I);z=osum(v.table,0,self.K,C,C,self.K)[1]
        for i in fr:
            a,w=self.a.get(v.pos,i)
            z+=w*self.a.prefix(v.pos,(i+1,I[1]),a)
            if ic[0]<min(ic[1],i):z+=w*self.a.high(v.pos,(ic[0],min(ic[1],i)),a)
        return z
    def set(self,v,i,rec):
        if not 0<=i<self.n:raise IndexError(i)
        rec=self.validate(rec);a,w=self.a.get(v.pos,i);c,z=rec
        if (a,w)==rec:return v
        p=i//self.b;new=self.a.set(v.pos,i,rec);t=v.table;l,r=self.block(p)
        diag=z*(self.a.high(v.pos,(l,i),c)+self.a.prefix(v.pos,(i+1,r),c))-w*(self.a.high(v.pos,(l,i),a)+self.a.prefix(v.pos,(i+1,r),a))
        for j in range(self.K):
            I=self.block(j)
            d=z*self.a.prefix(v.pos,I,c)-w*self.a.prefix(v.pos,I,a)
            t=oadd(t,0,self.K,p,j,(d,d if p<j else diag if p==j else 0),self.K)
            d=z*self.a.high(new,I,c)-w*self.a.high(new,I,a)
            t=oadd(t,0,self.K,j,p,(d,d if j<p else 0),self.K)
        return Version(new,t)
    def patch(self,v,changes,*,bulk=True,bucket=None):
        pairs=list(changes);seen=set();edits=[]
        for i,rec in pairs:
            if i in seen:raise ValueError('duplicate position')
            seen.add(i)
            if not 0<=i<self.n:raise IndexError(i)
            rec=self.validate(rec)
            if self.a.get(v.pos,i)!=rec:edits.append((i,rec))
        if not edits:return v
        if not bulk:
            for i,rec in edits:v=self.set(v,i,rec)
            return v
        old=self.a.materialize(v.pos);new=old.copy();pos=v.pos
        for i,rec in edits:new[i]=rec;pos=self.a.set(pos,i,rec)
        B=[[x[0] for x in row] for row in table_rows(v.table)]
        s=bucket or self.s
        if s<=0:raise ValueError('positive bucket size required')
        C=patch_matrix(B,old,new,[i for i,_ in edits],self.b,self.K,s)
        return Version(pos,self.table(C,new))

@dataclass(frozen=True, slots=True, eq=False)
class CompactVersion:
    uid: int
    pos: Pos
    parent: object
    depth: int
    jumps: tuple
    edit: object

class CompactBranchOrder(BranchOrder):
    """Point-only checkpoint mode. Mark metadata is auxiliary and mutable;
    version content and checkpoint tables are immutable."""
    def __init__(self,arr,U,block=None,spacing=None,bucket=None):
        from math import ceil
        b=block or ceil(len(arr)**(2/3))
        super().__init__(arr,U,b,bucket)
        self.h=spacing or b
        if self.h<=0:raise ValueError('positive spacing required')
        self.scan_threshold=b+self.h
        full=self.root
        self.root=CompactVersion(0,full.pos,None,0,(),None)
        self.marks={0:full};self.count=0
    @staticmethod
    def ancestor(v,d):
        if not 0<=d<=v.depth:raise ValueError('invalid ancestor depth')
        offset=v.depth-d;j=0
        while offset:
            if offset&1:v=v.jumps[j]
            offset>>=1;j+=1
        return v
    def nearest(self,v):
        m=self.ancestor(v,(v.depth//self.h)*self.h)
        if m.uid in self.marks:return m
        assert m.depth>=self.h
        m=self.ancestor(m,m.depth-self.h)
        assert m.uid in self.marks
        return m
    @staticmethod
    def path(a,v):
        out=[]
        while v is not a:
            out.append(v);v=v.parent
        return reversed(out)
    def set(self,v,i,rec):
        if not 0<=i<self.n:raise IndexError(i)
        rec=self.validate(rec);old=self.a.get(v.pos,i)
        if old==rec:return v
        pos=self.a.set(v.pos,i,rec);jumps=[v];j=0
        while j<len(jumps[-1].jumps):
            jumps.append(jumps[-1].jumps[j]);j+=1
        self.count+=1;w=CompactVersion(self.count,pos,v,v.depth+1,tuple(jumps),(i,old,rec))
        a=self.nearest(v)
        if w.depth-a.depth==2*self.h:
            m=self.ancestor(w,w.depth-self.h)
            assert m.uid not in self.marks
            rows=list(table_rows(self.marks[a.uid].table))
            for x in self.path(a,m):self.replay(rows,x)
            self.marks[m.uid]=Version(m.pos,obuild(rows,0,self.K,self.K))
        return w
    def replay(self,rows,v):
        i,(a,w),(c,z)=v.edit;p=i//self.b;old=v.parent.pos;new=v.pos;l,r=self.block(p)
        diag=z*(self.a.high(old,(l,i),c)+self.a.prefix(old,(i+1,r),c))-w*(self.a.high(old,(l,i),a)+self.a.prefix(old,(i+1,r),a))
        for j in range(self.K):
            I=self.block(j)
            d=z*self.a.prefix(old,I,c)-w*self.a.prefix(old,I,a)
            rows[p][j]=plus(rows[p][j],(d,d if p<j else diag if p==j else 0))
            d=z*self.a.high(new,I,c)-w*self.a.high(new,I,a)
            rows[j][p]=plus(rows[j][p],(d,d if j<p else 0))
    def patch(self,*args,**kwargs):raise NotImplementedError('compact mode supports point updates only')
    def greater_same(self,v,I,J):
        if isinstance(v,Version):return super().greater_same(v,I,J)
        a=self.nearest(v);ans=super().greater_same(self.marks[a.uid],I,J)
        for x in self.path(a,v):
            i,(q,w),(r,z)=x.edit
            if I[0]<=i<I[1]:ans+=z*self.a.prefix(x.parent.pos,J,r)-w*self.a.prefix(x.parent.pos,J,q)
            if J[0]<=i<J[1]:ans+=z*self.a.high(x.pos,I,r)-w*self.a.high(x.pos,I,q)
        return ans
    def inv(self,v,I):
        if isinstance(v,Version):return super().inv(v,I)
        self.interval(I);a=self.nearest(v);ans=super().inv(self.marks[a.uid],I)
        for x in self.path(a,v):
            i,(q,w),(r,z)=x.edit
            if I[0]<=i<I[1]:
                t=x.parent.pos;L=(I[0],i);R=(i+1,I[1])
                ans+=z*(self.a.high(t,L,r)+self.a.prefix(t,R,r))-w*(self.a.high(t,L,q)+self.a.prefix(t,R,q))
        return ans
