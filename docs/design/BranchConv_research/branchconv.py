"""Exact reference for the BranchConv index (Python 3.10+, standard library).

The rebuild backend is schoolbook convolution, deliberately not the imported
asymptotically fast circuit. Rebuild ticks are logical yields, not RAM steps.
Private mutable jobs are sequential, shared, and never change a version's value.
"""
from dataclasses import dataclass
from math import comb
from typing import Optional

@dataclass(frozen=True, slots=True)
class Node:
    key: int
    value: int
    left: Optional['Node'] = None
    right: Optional['Node'] = None
    height: int = 1
    size: int = 1

def height(t): return 0 if t is None else t.height

def size(t): return 0 if t is None else t.size

def node(k, v, l=None, r=None):
    return Node(k, v, l, r, 1 + max(height(l), height(r)), 1 + size(l) + size(r))

def rot_l(t):
    r = t.right
    return node(r.key, r.value, node(t.key, t.value, t.left, r.left), r.right)

def rot_r(t):
    l = t.left
    return node(l.key, l.value, l.left, node(t.key, t.value, l.right, t.right))

def balance(t):
    if height(t.left) > height(t.right) + 1:
        l = t.left
        if height(l.right) > height(l.left):
            t = node(t.key, t.value, rot_l(l), t.right)
        return rot_r(t)
    if height(t.right) > height(t.left) + 1:
        r = t.right
        if height(r.left) > height(r.right):
            t = node(t.key, t.value, t.left, rot_r(r))
        return rot_l(t)
    return t

def get(t, k):
    while t is not None:
        if k == t.key: return t.value
        t = t.left if k < t.key else t.right
    return 0

def put(t, k, v):
    if t is None: return node(k, v)
    if k == t.key: return node(k, v, t.left, t.right)
    if k < t.key: return balance(node(t.key, t.value, put(t.left, k, v), t.right))
    return balance(node(t.key, t.value, t.left, put(t.right, k, v)))

def items(t, reverse=False):
    stack = []
    while t is not None or stack:
        while t is not None:
            stack.append(t)
            t = t.right if reverse else t.left
        t = stack.pop()
        yield t.key, t.value
        t = t.left if reverse else t.right

def check_avl(t, lo=-1, hi=10**30):
    if t is None: return (0, 0)
    assert lo < t.key < hi
    hl, sl = check_avl(t.left, lo, t.key)
    hr, sr = check_avl(t.right, t.key, hi)
    assert abs(hl-hr) <= 1 and t.height == 1+max(hl,hr) and t.size == 1+sl+sr
    return t.height, t.size

@dataclass(frozen=True, slots=True)
class Base:
    # The lists are private, owned by a completed rebuild, and never mutated.
    a: list
    b: list
    c: list
    pa: list
    pb: list
    pc: list

class Job:
    __slots__ = ('generator', 'result', 'ticks')
    def __init__(self, generator):
        self.generator = generator
        self.result = None
        self.ticks = 0
    def advance(self, budget):
        consumed = 0
        while self.result is None and consumed < budget:
            consumed += 1
            self.ticks += 1
            try:
                next(self.generator)
            except StopIteration as stop:
                self.result = stop.value
                self.generator = None
        return consumed

@dataclass(frozen=True, slots=True)
class Version:
    owner: object
    depth: int
    base: Base
    delta: tuple
    pending: Optional[Job]
    tail: tuple

class BranchConv:
    def __init__(self, a, b, block, degree=0, modulus=None):
        if not len(a) == len(b) or not 1 <= block <= len(a):
            raise ValueError('equal nonempty lengths and 1 <= block <= n required')
        if degree < 0 or (modulus is not None and modulus < 2):
            raise ValueError('invalid degree or modulus')
        self.n, self.block, self.degree, self.modulus = len(a), block, degree, modulus
        self.owner = object()
        # Bound on generator yields + final StopIteration for schoolbook jobs.
        self.work_bound = self.n**2 + 8*self.n + block + 3
        self.budget = (self.work_bound + block - 1)//block
        a = [self.red(v) for v in a]
        b = [self.red(v) for v in b]
        initial = Job(self._build(a,b,(None,None)))
        initial.advance(self.work_bound)
        assert initial.result is not None
        self.root = Version(self.owner,0,initial.result,(None,None),None,(None,None))
        self.jobs = []  # test instrumentation; references also held by versions
        self.last_ticks = 0
        self.total_ticks = 0
        self.rotations = 0  # counts checkpoint promotions, not AVL rotations

    def red(self, x):
        return x if self.modulus is None else x % self.modulus

    def _prefix(self, values):
        p = [tuple(0 for _ in range(self.degree+1))]
        for i,v in enumerate(values):
            p.append(tuple(self.red(p[-1][k] + v*i**k) for k in range(self.degree+1)))
            yield
        return p

    def _build(self, a0, b0, delta):
        a,b = [],[]
        for src,dst in ((a0,a),(b0,b)):
            for v in src:
                dst.append(v)
                yield
        for target,root in zip((a,b),delta):
            for i,x in items(root):
                target[i] = self.red(target[i]+x)
                yield
        c=[]
        for _ in range(2*self.n-1):
            c.append(0)
            yield
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] = self.red(c[i+j]+x*y)
                yield
        pa=yield from self._prefix(a)
        pb=yield from self._prefix(b)
        pc=yield from self._prefix(c)
        return Base(a,b,c,pa,pb,pc)

    def _validate(self,v):
        if v.owner is not self.owner: raise ValueError('foreign version')

    def _check_index(self, side, i):
        if side not in (0,1) or not 0 <= i < self.n: raise IndexError((side,i))

    def get(self,v,side,i):
        self._validate(v); self._check_index(side,i)
        return self.red((v.base.a,v.base.b)[side][i]+get(v.delta[side],i))

    def _plus(self, roots, side, i, delta):
        r=put(roots[side],i,self.red(get(roots[side],i)+delta))
        return (r,roots[1]) if side==0 else (roots[0],r)

    def assign(self,v,side,i,value):
        return self.add(v,side,i,self.red(value-self.get(v,side,i)))

    def add(self,v,side,i,delta):
        self._validate(v); self._check_index(side,i)
        h=v.depth+1
        D=self._plus(v.delta,side,i,delta)
        E=v.tail
        J=v.pending
        base=v.base
        self.last_ticks=0
        if J is not None:
            E=self._plus(E,side,i,delta)
            self.last_ticks=J.advance(self.budget)
            self.total_ticks+=self.last_ticks
        if h % self.block==0:
            if J is not None:
                assert J.result is not None, 'deadline missed'
                base,D=J.result,E
                self.rotations+=1
            # Capture immutable roots; construction allocates only a job record.
            J=Job(self._build(base.a,base.b,D))
            self.jobs.append(J)
            E=(None,None)
        return Version(self.owner,h,base,D,J,E)

    def _moments(self,prefix,lo,hi,m):
        lo=max(0,lo); hi=min(len(prefix)-2,hi)
        if lo>hi: return (0,)*m
        return tuple(self.red(prefix[hi+1][k]-prefix[lo][k]) for k in range(m))

    def _shift(self,p,i):
        return tuple(self.red(sum(p[k]*comb(k,j)*i**(k-j) for k in range(j,len(p))))
                     for j in range(len(p)))

    def _dot(self,p,mom):
        return self.red(sum(a*b for a,b in zip(p,mom)))

    def _mixed(self,root,prefix,lo,hi,p):
        return self.red(sum(x*self._dot(self._shift(p,i),self._moments(prefix,lo-i,hi-i,len(p)))
                            for i,x in items(root)))

    def _cross_prefix(self,x,y,t,p):
        ys=iter(items(y)); nxt=next(ys,None)
        moment=[0]*len(p); result=0
        for i,u in items(x,reverse=True):
            while nxt is not None and nxt[0] <= t-i:
                j,v=nxt
                for k in range(len(p)):
                    moment[k]=self.red(moment[k]+v*j**k)
                nxt=next(ys,None)
            result=self.red(result+u*self._dot(self._shift(p,i),moment))
        return result

    def range_query(self,v,lo,hi,p=(1,)):
        return self.cross_range(v,v,lo,hi,p)

    def cross_range(self,v,w,lo,hi,p=(1,)):
        self._validate(v); self._validate(w)
        if v.base is not w.base: raise ValueError("versions do not share a base")
        if not 0 <= lo <= hi < 2*self.n-1: raise IndexError((lo,hi))
        if not 1 <= len(p) <= self.degree+1: raise ValueError('invalid polynomial degree')
        p=tuple(self.red(x) for x in p)
        x,y=v.delta[0],w.delta[1]; b=v.base
        return self.red(self._dot(p,self._moments(b.pc,lo,hi,len(p)))
                        +self._mixed(x,b.pb,lo,hi,p)+self._mixed(y,b.pa,lo,hi,p)
                        +self._cross_prefix(x,y,hi,p)-self._cross_prefix(x,y,lo-1,p))

    def coefficient(self,v,k): return self.range_query(v,k,k)

    def check_invariants(self,v):
        self._validate(v)
        for r in v.delta+v.tail: check_avl(r, -1,self.n)
        d=sum(map(size,v.delta)); e=sum(map(size,v.tail)); r=v.depth % self.block
        if v.depth < self.block:
            assert v.pending is None and d<=v.depth and e==0
        else:
            assert v.pending is not None and d<=self.block+r and e<=r
        assert self.last_ticks<=self.budget
