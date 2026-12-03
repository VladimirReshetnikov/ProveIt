"""Exact reference for the Versioned Range Join Index (VRJI).

Python dicts replace the paper's deterministic balanced dictionaries. The dense
kernel and the frozen entry oracle are naive, not the claimed fast algorithms.
All indices and ranges are zero-based and half-open.
"""
from dataclasses import dataclass
from collections import defaultdict
from functools import cmp_to_key
from math import isqrt


def pow2(n):
    return 1 << (max(1, n)-1).bit_length()


def chain(p, cap):
    j = p + cap
    while j:
        yield j
        j //= 2


def cover(l, r, cap):
    l += cap; r += cap
    while l < r:
        if l & 1:
            yield l; l += 1
        if r & 1:
            r -= 1; yield r
        l //= 2; r //= 2


class Kernel:
    def __init__(self, U, kind):
        assert U >= 1 and kind in ('eq', 'lt', 'abs')
        self.U, self.P, self.kind = U, pow2(U), kind
        self.D = U if kind == 'eq' else max(1, (self.P-1)*(4 if kind == 'abs' else 1))

    def feat(self, rec, side):
        x, w = rec
        if not w:
            return []
        if self.kind == 'eq':
            return [(x, w)]
        out = []
        child = self.P + x
        while child > 1:
            h, right = child // 2 - 1, child & 1
            if self.kind == 'lt':
                if side == right:
                    out.append((h, w))
            else:
                # x<y: y-x; x>y: x-y, disjoint feature channels.
                j = 4*h
                if side == 0 and not right:
                    out += [(j,w),(j+1,-w*x)]
                elif side == 1 and right:
                    out += [(j,w*x),(j+1,w)]
                elif side == 0 and right:
                    out += [(j+2,w*x),(j+3,w)]
                else:
                    out += [(j+2,w),(j+3,-w*x)]
            child //= 2
        return [(i,v) for i,v in out if v]

    def direct(self, a, b):
        x,u = a; y,v = b
        return u*v*({'eq': int(x==y), 'lt': int(x<y), 'abs': abs(x-y)}[self.kind])


@dataclass(frozen=True, slots=True)
class FNode:
    left: object = None
    right: object = None
    value: int = 0


def fadd(t, k, v, cap):
    if not v:
        return t
    if cap == 1:
        val = (0 if t is None else t.value)+v
        return FNode(value=val) if val else None
    a,b = (None,None) if t is None else (t.left,t.right)
    if k < cap//2:
        a = fadd(a,k,v,cap//2)
    else:
        b = fadd(b,k-cap//2,v,cap//2)
    return FNode(a,b) if a is not None or b is not None else None


def fget(t, k, cap):
    while t is not None and cap > 1:
        cap //= 2
        if k < cap:
            t = t.left
        else:
            t = t.right; k -= cap
    return 0 if t is None else t.value


@dataclass(frozen=True, slots=True)
class Node:
    id: int
    left: object
    right: object
    rec: object
    summaries: tuple


class VRJI:
    def __init__(self, initial, kernel):
        assert initial
        self.n, self.cap, self.kernel = len(initial), pow2(len(initial)), kernel
        self.fc = pow2(kernel.D)
        self.pool = {}
        self.next_id = 0
        root = self.leaf((0,0))
        h = 0
        while (1 << h) < self.cap:
            h += 1
            root = self.branch(root,root,h,(None,None))
        for p,rec in enumerate(initial):
            self.check_record(rec)
            root = self.replace(root,p,rec,self.cap)
        self.roots = [root]
        self.depth = [0]
        self.up = [[0]]

    def check_record(self,rec):
        assert 0 <= rec[0] < self.kernel.U and isinstance(rec[1],int)

    def adjust(self, sums, old, new):
        ans = list(sums)
        for side in (0,1):
            for i,v in self.kernel.feat(old,side):
                ans[side] = fadd(ans[side],i,-v,self.fc)
            for i,v in self.kernel.feat(new,side):
                ans[side] = fadd(ans[side],i,v,self.fc)
        return tuple(ans)

    def leaf(self,rec):
        key = ('L',rec)
        if key not in self.pool:
            self.pool[key] = Node(self.next_id,None,None,rec,self.adjust((None,None),(0,0),rec))
            self.next_id += 1
        return self.pool[key]

    def branch(self,a,b,h,sums):
        key = ('B',h,a.id,b.id)
        if key not in self.pool:
            self.pool[key] = Node(self.next_id,a,b,None,sums)
            self.next_id += 1
        return self.pool[key]

    def get_root(self,t,p,cap):
        while cap > 1:
            cap //= 2
            if p < cap:
                t = t.left
            else:
                t = t.right; p -= cap
        return t.rec

    def get(self,v,p):
        assert 0 <= p < self.n
        return self.get_root(self.roots[v],p,self.cap)

    def replace(self,t,p,rec,cap):
        old = self.get_root(t,p,cap)
        if old == rec:
            return t
        def walk(u,p,c):
            if c == 1:
                return self.leaf(rec)
            h = c.bit_length()-1
            a,b = u.left,u.right
            if p < c//2:
                a = walk(a,p,c//2)
            else:
                b = walk(b,p-c//2,c//2)
            key = ('B',h,a.id,b.id)
            if key in self.pool:
                return self.pool[key]
            return self.branch(a,b,h,self.adjust(u.summaries,old,rec))
        return walk(t,p,cap)

    def set(self,v,p,rec):
        assert 0 <= p < self.n
        self.check_record(rec)
        self.roots.append(self.replace(self.roots[v],p,rec,self.cap))
        depth = self.depth[v]+1
        self.depth.append(depth)
        u = [v]
        for j in range(1, depth.bit_length()):
            a = u[j-1]
            u.append(self.up[a][j-1] if j-1 < len(self.up[a]) else 0)
        self.up.append(u)
        return len(self.roots)-1

    def jump(self,v,k):
        j=0
        while k:
            if k & 1:
                v = self.up[v][j] if j < len(self.up[v]) else 0
            j += 1; k //= 2
        return v

    def lca(self,v,w):
        if self.depth[v] < self.depth[w]:
            v,w = w,v
        v = self.jump(v,self.depth[v]-self.depth[w])
        if v == w:
            return v
        for j in range(self.depth[v].bit_length()-1,-1,-1):
            a = self.up[v][j] if j < len(self.up[v]) else 0
            b = self.up[w][j] if j < len(self.up[w]) else 0
            if a != b:
                v,w=a,b
        return self.up[v][0]

    def preorder_cmp(self,v,w):
        if v == w:
            return 0
        a = self.lca(v,w)
        if a == v:
            return -1
        if a == w:
            return 1
        x = self.jump(v,self.depth[v]-self.depth[a]-1)
        y = self.jump(w,self.depth[w]-self.depth[a]-1)
        return -1 if x < y else 1

    def ordered(self,vs):
        return sorted(set(vs),key=cmp_to_key(self.preorder_cmp))

    def materialize(self,v):
        out=[]
        def visit(t):
            if t.rec is not None:
                out.append(t.rec)
            else:
                visit(t.left); visit(t.right)
        visit(self.roots[v])
        return out[:self.n]

    def diff(self,v,w,l=0,r=None):
        if r is None:
            r=self.n
        def visit(a,b,lo,hi):
            if a.id==b.id or hi<=l or lo>=r:
                return
            if hi-lo==1:
                yield lo,a.rec,b.rec
            else:
                mid=(lo+hi)//2
                yield from visit(a.left,b.left,lo,mid)
                yield from visit(a.right,b.right,mid,hi)
        yield from visit(self.roots[v],self.roots[w],0,self.cap)

    def nodes(self,v,l,r):
        def visit(t,lo,hi):
            if hi<=l or lo>=r:
                return
            if l<=lo and hi<=r:
                yield t
            else:
                mid=(lo+hi)//2
                yield from visit(t.left,lo,mid)
                yield from visit(t.right,mid,hi)
        yield from visit(self.roots[v],0,self.cap)

    def point(self,rec,side,v,l,r):
        # contribution of rec in operand side, against opposite range
        ns=list(self.nodes(v,l,r))
        return sum(w*fget(t.summaries[1-side],i,self.fc)
                   for i,w in self.kernel.feat(rec,side) for t in ns)

    def single(self,q):
        v,l,r,w,s,t=q
        if min(r-l,t-s) >= self.kernel.D:
            a,b=list(self.nodes(v,l,r)),list(self.nodes(w,s,t))
            return sum(sum(fget(x.summaries[0],i,self.fc) for x in a)*
                       sum(fget(y.summaries[1],i,self.fc) for y in b)
                       for i in range(self.kernel.D))
        if r-l <= t-s:
            return sum(self.point(self.get(v,p),0,w,s,t) for p in range(l,r))
        return sum(self.point(self.get(w,p),1,v,l,r) for p in range(s,t))

    def compile(self,qs,order=None):
        vs={q[i] for q in qs for i in (0,3)}
        if not qs:
            return {},{},set(),[],0
        vs=self.ordered(vs) if order is None else list(order)
        assert len(vs)==len(set(vs)) and set(vs)=={q[i] for q in qs for i in (0,3)}
        at={v:i for i,v in enumerate(vs)}
        tc=pow2(len(vs)); X=defaultdict(dict); Y=defaultdict(dict)
        starts=[0]*self.n; active=self.materialize(vs[0]); L=0
        def emit(p,a,b,rec):
            if a==b:
                return
            lf=self.kernel.feat(rec,0); rf=self.kernel.feat(rec,1)
            for u in cover(a,b,tc):
                for z in chain(p,self.cap):
                    k=(u,z)
                    for mat,fs in ((X,lf),(Y,rf)):
                        if fs:
                            row=mat[k]
                            for j,x in fs:
                                val=row.get(j,0)+x
                                if val:
                                    row[j]=val
                                else:
                                    row.pop(j,None)
        for i in range(1,len(vs)):
            for p,old,new in self.diff(vs[i-1],vs[i]):
                assert active[p]==old
                emit(p,starts[p],i,old)
                active[p]=new; starts[p]=i; L+=1
        for p,rec in enumerate(active):
            emit(p,starts[p],len(vs),rec)
        def rows(v,l,r):
            return [(u,z) for u in chain(at[v],tc) for z in cover(l,r,self.cap)]
        masks=set(); requests=[]
        for v,l,r,w,s,t in qs:
            req=[(a,b) for a in rows(v,l,r) for b in rows(w,s,t)]
            requests.append(req); masks.update(req)
        return X,Y,masks,requests,L

    def batch(self,qs,order=None,threshold=None):
        X,Y,masks,req,L=self.compile(qs,order)
        vals=masked(X,Y,masks,threshold)
        return [sum(vals[z] for z in group) for group in req],L


def dot(a,b):
    if len(a)>len(b):
        a,b=b,a
    return sum(x*b.get(k,0) for k,x in a.items())


def masked(X,Y,W,threshold=None):
    """Heavy/light masked multiplication, with naive dense heavy core."""
    M=2+sum(map(len,X.values()))+sum(map(len,Y.values()))+len(W)
    d=threshold if threshold is not None else max(1,isqrt(M))
    out={p:0 for p in W}; H=set()
    for a,b in W:
        x,y=X.get(a,{}),Y.get(b,{})
        if min(len(x),len(y))<=d:
            out[a,b]=dot(x,y)
        else:
            H.add((a,b))
    hx={a for a,b in H}; hy={b for a,b in H}
    lx=defaultdict(list); ly=defaultdict(list)
    for a in hx:
        for k,x in X[a].items():
            lx[k].append((a,x))
    for b in hy:
        for k,y in Y[b].items():
            ly[k].append((b,y))
    middle=[]
    for k in lx.keys() & ly.keys():
        if len(lx[k])+len(ly[k])<=d:
            for a,x in lx[k]:
                for b,y in ly[k]:
                    if (a,b) in H:
                        out[a,b]+=x*y
        else:
            middle.append(k)
    # Explicit dense multiplication of the heavy submatrices (small tests only).
    aa,bb=list(hx),list(hy)
    left=[[X[a].get(k,0) for k in middle] for a in aa]
    right=[[Y[b].get(k,0) for k in middle] for b in bb]
    for i,a in enumerate(aa):
        for j,b in enumerate(bb):
            if (a,b) in H:
                out[a,b]+=sum(x*y for x,y in zip(left[i],right[j]))
    return out


class Frozen:
    """Functional mock of AF-F14: exact sparse prefix rows, naive entry oracle."""
    def __init__(self,store,anchors,b):
        assert b>=1
        self.store=store; self.b=b
        self.rows={}
        for a in set(anchors):
            acc=[{},{}]; self.rows[a,0]=({}, {})
            for j,rec in enumerate(store.materialize(a),1):
                for side in (0,1):
                    for i,w in store.kernel.feat(rec,side):
                        val=acc[side].get(i,0)+w
                        if val:
                            acc[side][i]=val
                        else:
                            acc[side].pop(i,None)
                if j % b==0 or j==store.n:
                    self.rows[a,j]=tuple(x.copy() for x in acc)

    def entry(self,a,i,b,j):
        return dot(self.rows[a,i][0],self.rows[b,j][1])

    def split(self,l,r):
        b=self.b; x=((l+b-1)//b)*b; y=(r//b)*b
        if r==self.store.n:
            y=r
        if x>=y:
            return (l,l),list(range(l,r))
        return (x,y),list(range(l,x))+list(range(y,r))

    def anchor_join(self,a,l,r,b,s,t):
        S=self.store
        (x,y),fl=self.split(l,r); (u,v),fr=self.split(s,t)
        ans=0
        if x<y and u<v:
            ans=self.entry(a,y,b,v)-self.entry(a,x,b,v)-self.entry(a,y,b,u)+self.entry(a,x,b,u)
        ans+=sum(S.point(S.get(a,p),0,b,s,t) for p in fl)
        ans+=sum(S.point(S.get(b,p),1,a,x,y) for p in fr)
        return ans

    def near(self,q,a,b):
        S=self.store; v,l,r,w,s,t=q
        # Reference uses the same bounded-difference fallback; b is also a query scale.
        F=min(S.kernel.D,r-l,t-s)
        if F<=self.b:
            return S.single(q)
        da=[]; db=[]
        for diff,arr in ((S.diff(a,v,l,r),da),(S.diff(b,w,s,t),db)):
            for change in diff:
                arr.append(change)
                if len(da)+len(db)>F:
                    return S.single(q)
        ans=self.anchor_join(a,l,r,b,s,t)
        for p,old,new in da:
            ans+=S.point(new,0,w,s,t)-S.point(old,0,w,s,t)
        for p,old,new in db:
            ans+=S.point(new,1,a,l,r)-S.point(old,1,a,l,r)
        return ans


class DenseFrozen(Frozen):
    """Materialized prefix-pair table built by the selected-snapshot batch compiler."""
    def __init__(self,store,anchors,b):
        assert b>=1
        self.store=store; self.b=b
        anchors=store.ordered(anchors)
        ends=sorted(set(range(0,store.n+1,b)) | {store.n})
        ps=[(a,i) for a in anchors for i in ends]
        qs=[(a,0,i,c,0,j) for a,i in ps for c,j in ps]
        vals,self.variation=store.batch(qs)
        self.table={(a,i,c,j):value for (a,_,i,c,_,j),value in zip(qs,vals)}

    def entry(self,a,i,b,j):
        return self.table[a,i,b,j]
