"""Reference semantics of ForkCycle, NOT the fast Assadi--Shah backend.

Immutable binary word memory, exact hash-consing (Python dictionaries rather
than the theoretical deterministic balanced interner), scratch-only trials.
Python integers are exact. No randomized fingerprints are used for equality.
"""
from dataclasses import dataclass
from itertools import combinations

@dataclass(frozen=True, slots=True)
class Mem:
    left: 'Mem | None' = None
    right: 'Mem | None' = None

LEAF = Mem()

def read(root, h, a):
    while root is not None and h:
        h -= 1
        root = root.right if a >> h & 1 else root.left
    return root is not None

def write(root, h, a, b):
    if not h:
        return LEAF if b else None
    l, r = (root.left, root.right) if root is not None else (None, None)
    if a >> (h-1) & 1:
        r = write(r, h-1, a, b)
    else:
        l = write(l, h-1, a, b)
    return Mem(l, r) if l is not None or r is not None else None

def memory_keys(root, h, p=0):
    if root is None:
        return
    if not h:
        yield p
    else:
        yield from memory_keys(root.left, h-1, p*2)
        yield from memory_keys(root.right, h-1, p*2+1)

class CanonicalTrie:
    def __init__(self, height):
        self.height = height
        # 0 is empty at any height, 1 is a present leaf.
        self.nodes = [None, None]
        self.intern = {}

    def children(self, i):
        return (0, 0) if i == 0 else self.nodes[i][1:3]

    def make(self, h, l, r):
        if l == r == 0:
            return 0
        key = h, l, r
        if key not in self.intern:
            self.intern[key] = len(self.nodes)
            self.nodes.append(key)
        return self.intern[key]

    def set(self, i, a, b, h=None):
        h = self.height if h is None else h
        if not h:
            return int(b)
        l, r = self.children(i)
        if a >> (h-1) & 1:
            r = self.set(r, a, b, h-1)
        else:
            l = self.set(l, a, b, h-1)
        return self.make(h, l, r)

    def has(self, i, a):
        for h in range(self.height-1, -1, -1):
            if not i:
                return False
            i = self.children(i)[a >> h & 1]
        return bool(i)

    def keys(self, i, h=None, p=0):
        h = self.height if h is None else h
        if i == 0:
            return
        if h == 0:
            yield p
        else:
            l, r = self.children(i)
            yield from self.keys(l, h-1, p*2)
            yield from self.keys(r, h-1, p*2+1)

    def diff(self, i, j):
        a, b = [], []
        def visit(x, y, h, p):
            if x == y:
                return
            if h == 0:
                (a if x else b).append(p)
                return
            xl, xr = self.children(x)
            yl, yr = self.children(y)
            visit(xl, yl, h-1, p*2)
            visit(xr, yr, h-1, p*2+1)
        visit(i, j, self.height, 0)
        return a, b

@dataclass(frozen=True, slots=True)
class State:
    memory: Mem | None
    total: int
    size: int

@dataclass(frozen=True, slots=True)
class Version:
    owner: object
    root: int
    state: State

class ForkCycle:
    def __init__(self, n, capacity=None):
        if n < 2:
            raise ValueError('n must be at least 2')
        self.n = n
        self.capacity = n*(n-1)//2 if capacity is None else capacity
        if self.capacity < 0:
            raise ValueError('negative capacity')
        self.h = (n*n-1).bit_length()
        self.trie = CanonicalTrie(self.h)
        self.token = object()
        self.empty = Version(self.token, 0, State(None, 0, 0))

    def _check(self, v):
        if not isinstance(v, Version) or v.owner is not self.token:
            raise ValueError('foreign snapshot')

    def _key(self, u, v):
        if not (isinstance(u, int) and isinstance(v, int) and 0 <= u < self.n and 0 <= v < self.n and u != v):
            raise ValueError('invalid edge')
        return min(u, v)*self.n + max(u, v)

    def _edit(self, s, a, b):
        if read(s.memory, self.h, a) == b:
            return s
        if b and s.size >= self.capacity:
            raise ValueError('capacity exceeded')
        u, v = divmod(a, self.n)
        delta = 0
        # Each simple u-x-y-v path corresponds to exactly one cycle
        # containing edge u-v; enumerate each orientation of its middle edge.
        for e in memory_keys(s.memory, self.h):
            x, y = divmod(e, self.n)
            if u in (x,y) or v in (x,y):
                continue
            for p,q in ((x,y),(y,x)):
                delta += int(read(s.memory, self.h, self._key(u,p)) and
                             read(s.memory, self.h, self._key(q,v)))
        sign = 1 if b else -1
        return State(write(s.memory, self.h, a, b), s.total+sign*delta, s.size+sign)

    def set_edge(self, v, u, w, present):
        self._check(v)
        a = self._key(u,w)
        if present not in (True, False):
            raise ValueError('invalid presence bit')
        s = self._edit(v.state, a, bool(present))
        if s is v.state:
            return v
        return Version(self.token, self.trie.set(v.root, a, bool(present)), s)

    def count(self, v):
        self._check(v)
        return v.state.total

    def has_edge(self, v, u, w):
        self._check(v)
        return self.trie.has(v.root, self._key(u,w))

    def edges(self, v):
        self._check(v)
        return {divmod(a,self.n) for a in self.trie.keys(v.root)}

    def diff(self, v, w):
        self._check(v); self._check(w)
        a,b = self.trie.diff(v.root,w.root)
        return ({divmod(e,self.n) for e in a}, {divmod(e,self.n) for e in b})

    def impact(self, v, u, w, present):
        self._check(v)
        if present not in (True, False):
            raise ValueError('invalid presence bit')
        return self._edit(v.state, self._key(u,w), bool(present)).total-v.state.total

    @staticmethod
    def _static_count(edges):
        adj = {}
        for u,v in edges:
            adj.setdefault(u,set()).add(v)
            adj.setdefault(v,set()).add(u)
        total = 0
        for u,v in combinations(adj,2):
            x = len(adj[u] & adj[v])
            total += x*(x-1)//2
        assert total % 2 == 0
        return total//2

    def common(self, v, w, method='trial'):
        self._check(v); self._check(w)
        if method not in ('trial','static'):
            raise ValueError('reference method must be trial or static')
        if v.root == w.root:
            return v.state.total
        if method == 'static':
            s,t = (v,w) if v.state.size <= w.state.size else (w,v)
            return self._static_count(divmod(a,self.n) for a in self.trie.keys(s.root)
                                      if self.trie.has(t.root,a))
        a,b = self.trie.diff(v.root,w.root)
        s, deletes = (v.state,a) if len(a)<=len(b) else (w.state,b)
        for e in deletes:
            s = self._edit(s,e,False)
        return s.total

    def turnover(self, v, w, method='trial'):
        c = self.common(v,w,method)
        return self.count(v)-c, c, self.count(w)-c

    def part(self, v, edges):
        self._check(v)
        f = sorted({self._key(u,w) for u,w in edges})
        if len(f)>4 or any(not self.trie.has(v.root,a) for a in f):
            return 0
        result=0
        for j in range(len(f)+1):
            for subset in combinations(f,j):
                s=v.state
                for a in subset:
                    s=self._edit(s,a,False)
                result += (-1)**j*s.total
        return result

    def audit(self,v):
        return {e:self.part(v,[e]) for e in self.edges(v)}
