"""BranchMode semantic prototype (Python 3.10+, standard library only).

The heavy oracle is an explicit sorted-list substitute, NOT the fast
Sandlund--Xu kernel. The scheduler budgets logical generator steps, not
machine instructions. Persistent array, occurrence and window roots are
path copied. Half-open interval API. No concurrency or version deletion.
"""
from __future__ import annotations
from dataclasses import dataclass
from bisect import bisect_left, bisect_right
from collections import Counter
import heapq


@dataclass(frozen=True, slots=True)
class Node:
    left: Node | None = None
    right: Node | None = None
    val: object = None


def read(t, lo, hi, i, default=None):
    if t is None:
        return default
    if hi-lo == 1:
        return t.val
    mid = (lo+hi)//2
    return read(t.left, lo, mid, i, default) if i < mid else read(t.right, mid, hi, i, default)


def write(t, lo, hi, i, value):
    if hi-lo == 1:
        return None if value is None else Node(val=value)
    mid = (lo+hi)//2
    a, b = (t.left, t.right) if t else (None, None)
    if i < mid:
        a = write(a, lo, mid, i, value)
    else:
        b = write(b, mid, hi, i, value)
    return Node(a, b) if a or b else None


def cnt(t):
    return t.val if t else 0


def occ_set(t, lo, hi, i, present):
    if hi-lo == 1:
        return Node(val=1) if present else None
    mid = (lo+hi)//2
    a,b = (t.left,t.right) if t else (None,None)
    if i < mid:
        a = occ_set(a,lo,mid,i,present)
    else:
        b = occ_set(b,mid,hi,i,present)
    return Node(a,b,cnt(a)+cnt(b)) if a or b else None


def rank(t, lo, hi, p):
    """Number of stored positions strictly below p."""
    if t is None or p <= lo:
        return 0
    if hi <= p:
        return cnt(t)
    mid = (lo+hi)//2
    return rank(t.left,lo,mid,p)+rank(t.right,mid,hi,p)


def select(t, lo, hi, k):
    assert t is not None and 0 <= k < cnt(t)
    if hi-lo == 1:
        return lo
    mid=(lo+hi)//2
    lc=cnt(t.left)
    return select(t.left,lo,mid,k) if k<lc else select(t.right,mid,hi,k-lc)


INF = (float('inf'),float('inf'))


def best(t):
    return t.val if t else INF


def win_set(t, lo, hi, i, end):
    if hi-lo == 1:
        return None if end is None else Node(val=(end,i))
    mid=(lo+hi)//2
    a,b=(t.left,t.right) if t else (None,None)
    if i<mid:
        a=win_set(a,lo,mid,i,end)
    else:
        b=win_set(b,mid,hi,i,end)
    return Node(a,b,min(best(a),best(b))) if a or b else None


def suffix_min(t, lo, hi, l):
    if t is None or hi<=l:
        return INF
    if l<=lo:
        return best(t)
    mid=(lo+hi)//2
    return min(suffix_min(t.left,lo,mid,l),suffix_min(t.right,mid,hi,l))


@dataclass(frozen=True, slots=True)
class Version:
    arr: Node
    colors: Node | None
    windows: tuple
    parent: int | None
    edit: tuple | None


class ExplicitJob:
    """Resumable substitute: list all heavy colors in decreasing count order.

    Each yield is a logical bounded-size action (some Python operations cost
    logarithmic or implementation-dependent time). The paper uses a different
    static oracle and a RAM-instruction quantum.
    """
    def __init__(self, arena, v):
        self.arena, self.v = arena,v
        self.table={}
        self.ready=False
        self.steps=0
        self.quanta=0
        self.gen=self.build()

    def build(self):
        a=self.arena
        v=a.versions[self.v]
        counts={}
        for i in range(a.n):
            c=read(v.arr,0,a.n,i)
            counts[c]=counts.get(c,0)+1
            yield
        heavy=[]
        for c,f in counts.items():
            if f>a.F:
                heavy.append(c)
            yield
        self.heavy=heavy
        pref={}
        for c in heavy:
            occ=a.occ(v,c)
            for j,p in enumerate(a.bounds):
                pref[c,j]=rank(occ,0,a.n,p)
                yield
        for i in range(len(a.bounds)):
            for j in range(i,len(a.bounds)):
                heap=[]
                for c in heavy:
                    heapq.heappush(heap,(-(pref[c,j]-pref[c,i]),c))
                    yield
                row=[]
                while heap:
                    row.append(heapq.heappop(heap))
                    yield
                self.table[i,j]=row
                yield
        # The publication happens only after generator exhaustion.

    def advance(self,budget):
        if self.ready:
            return
        self.quanta+=1
        for _ in range(budget):
            self.steps+=1
            try:
                next(self.gen)
            except StopIteration:
                self.ready=True
                self.gen=None
                break

    def query(self,i,j,excluded):
        assert self.ready
        probes=0
        for neg,c in self.table[i,j]:
            probes+=1
            if c not in excluded:
                assert probes<=len(excluded)+1
                return c,-neg
        return None,0


class BranchMode:
    def __init__(self, values, F, block, h, bits=16):
        self.n=len(values)
        assert 1<=F<=self.n and 1<=block<=self.n and h>=1 and bits>=2
        self.F,self.block,self.h=F,block,h
        self.U=1<<bits
        self.bounds=list(range(0,self.n,block))+[self.n]
        self.versions=[]
        self.marks={}
        self.charged=set()  # proof instrumentation, not needed by algorithm
        self.max_ready_distance=0
        self.max_update_steps=0
        self.promotions=0
        self.retroactive_promotions=0
        self.max_job_steps=0
        self.completed=0
        self.query_count=0
        self.light_edits=0
        n=self.n
        arr=colors=None
        bycolor={}
        for p,c in enumerate(values):
            key=self.key(c)
            arr=write(arr,0,n,p,c)
            bycolor.setdefault(c,[]).append(p)
        wins=[None]*(F+1)
        for c,positions in bycolor.items():
            occ=None
            for i,p in enumerate(positions):
                occ=occ_set(occ,0,n,p,True)
                for k in range(1,min(F,len(positions)-i)+1):
                    wins[k]=win_set(wins[k],0,n,p,positions[i+k-1])
            colors=write(colors,0,self.U,self.key(c),occ)
        self.versions.append(Version(arr,colors,tuple(wins),None,None))
        m=len(self.bounds)
        H=n//(F+1)
        self.work_bound=2*n+m*H+m*m*(2*H+1)+10
        self.quantum=(self.work_bound+h-1)//h
        job=ExplicitJob(self,0)
        job.advance(self.work_bound)
        assert job.ready and job.steps<=self.work_bound
        self.marks[0]=job

    def key(self,c):
        assert isinstance(c,int) and -self.U//2<=c<self.U//2
        return c+self.U//2

    def occ(self,v,c):
        return read(v.colors,0,self.U,self.key(c))

    def get(self,v,p):
        assert 0<=p<self.n
        return read(self.versions[v].arr,0,self.n,p)

    def frequency(self,v,c,l,r):
        t=self.occ(self.versions[v],c)
        return rank(t,0,self.n,r)-rank(t,0,self.n,l)

    def _change_windows(self,wins,occ,p,insert):
        """Replace all affected starts in this color's truncated windows."""
        n,F=self.n,self.F
        j=rank(occ,0,n,p)
        present=rank(occ,0,n,p+1)>j
        assert present != insert
        pred=[select(occ,0,n,k) for k in range(max(0,j-F+1),j)]
        k0=j+int(present)
        succ=[select(occ,0,n,k) for k in range(k0,min(cnt(occ),k0+F))]
        before=pred+([p] if present else [])+succ
        after=pred+([p] if insert else [])+succ
        edits=0
        for i,start in enumerate(pred+[p]):
            for k in range(1,F+1):
                j=i+k-1
                old=before[j] if (start!=p or present) and j<len(before) else None
                new=after[j] if (start!=p or insert) and j<len(after) else None
                if old!=new:
                    wins[k]=win_set(wins[k],0,n,start,new)
                    edits+=1
        self.light_edits+=edits
        assert edits<=F*F

    def _nearest(self,v,ready=False):
        path=[]
        while v not in self.marks or (ready and not self.marks[v].ready):
            path.append(v)
            v=self.versions[v].parent
            assert v is not None
        return v,path

    def set(self,v,p,c):
        assert 0<=p<self.n
        self.key(c)
        old=self.get(v,p)
        parent=self.versions[v]
        if old==c:
            arr,colors,wins=parent.arr,parent.colors,parent.windows
        else:
            arr=write(parent.arr,0,self.n,p,c)
            x,y=self.occ(parent,old),self.occ(parent,c)
            wins=list(parent.windows)
            self._change_windows(wins,x,p,False)
            self._change_windows(wins,y,p,True)
            wins=tuple(wins)
            colors=write(parent.colors,0,self.U,self.key(old),occ_set(x,0,self.n,p,False))
            colors=write(colors,0,self.U,self.key(c),occ_set(y,0,self.n,p,True))
        w=len(self.versions)
        self.versions.append(Version(arr,colors,wins,v,(p,old,c)))
        a,path=self._nearest(w)
        assert len(path)<=2*self.h
        job=self.marks[a]
        if not job.ready:
            steps=job.steps
            job.advance(self.quantum)
            self.max_update_steps=max(self.max_update_steps,job.steps-steps)
            assert job.quanta<=self.h
            if job.ready:
                self.completed+=1
                self.max_job_steps=max(self.max_job_steps,job.steps)
        if len(path)==2*self.h:
            # Nearest old mark must be ready at the instant of promotion.
            assert job.ready
            pmark=path[self.h]
            assert pmark not in self.marks
            charge=set(path[:self.h])
            assert not (charge & self.charged)
            self.charged |= charge
            self.marks[pmark]=ExplicitJob(self,pmark)
            self.promotions+=1
            self.retroactive_promotions+=int(pmark<w)
        assert self.promotions*self.h<=w
        a2,path2=self._nearest(w,True)
        assert len(path2)<3*self.h
        self.max_ready_distance=max(self.max_ready_distance,len(path2))
        return w

    def clipped(self,v,l,r):
        """Return a witness and min(F, maximum frequency)."""
        lo,hi=1,self.F+1
        while hi-lo>1:
            k=(lo+hi)//2
            end,_=suffix_min(self.versions[v].windows[k],0,self.n,l)
            if end<r:
                lo=k
            else:
                hi=k
        end,start=suffix_min(self.versions[v].windows[lo],0,self.n,l)
        assert end<r
        return self.get(v,start),lo

    def mode(self,v,l,r):
        assert 0<=l<r<=self.n
        self.query_count+=1
        a,path=self._nearest(v,True)
        assert len(path)<3*self.h
        self.max_ready_distance=max(self.max_ready_distance,len(path))
        dirty=set()
        for w in path:
            _,x,y=self.versions[w].edit
            if x!=y:
                dirty.update((x,y))
        assert len(dirty)<=2*len(path)
        light,_=self.clipped(v,l,r)
        candidates=dirty|{light}
        i=bisect_left(self.bounds,l)
        j=bisect_right(self.bounds,r)-1
        if i>=j:
            candidates.update(self.get(v,p) for p in range(l,r))
        else:
            candidates.update(self.get(v,p) for p in range(l,self.bounds[i]))
            candidates.update(self.get(v,p) for p in range(self.bounds[j],r))
            color,f=self.marks[a].query(i,j,dirty)
            if color is not None and f>0:
                candidates.add(color)
        f,c=max((self.frequency(v,c,l,r),-c) for c in candidates)
        assert f>0
        return -c,f

    def validate_scheduler(self):
        for v in range(len(self.versions)):
            _,p=self._nearest(v)
            _,q=self._nearest(v,True)
            assert len(p)<2*self.h and len(q)<3*self.h
        assert self.promotions*self.h==len(self.charged)
        assert self.promotions*self.h<=len(self.versions)-1
        for v,job in self.marks.items():
            assert job.steps<=self.work_bound
            assert job.ready or job.quanta<self.h
            if v and job.ready:
                assert job.quanta<=self.h


def brute(values,l,r):
    d=Counter(values[l:r]); f=max(d.values())
    return f,{c for c,x in d.items() if x==f}
