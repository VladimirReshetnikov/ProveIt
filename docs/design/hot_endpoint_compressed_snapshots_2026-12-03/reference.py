"""Reference implementation of the compressed-snapshot compiler.

The imported fast static index is represented by a slow exact product oracle.
Parameters b and h can be chosen small to exercise promotions/rebuilds. This
code tests the dynamic logic, NOT the asymptotic speed of the imported oracle.
All indices are zero-based; intervals are half-open.
"""
from collections import Counter
from fractions import Fraction


def copy_matrix(A):
    return [row[:] for row in A]


class DenseReferenceOracle:
    """Exact static oracle with immutable input; intentionally naive build."""
    def __init__(self, A, B, w):
        n, d = len(A), len(w)
        self.table = [[sum(A[i][k] * w[k] * B[k][j] for k in range(d))
                       for j in range(n)] for i in range(n)]

    def query(self, i, j):
        return self.table[i][j]


class MixedIndex:
    def __init__(self, A, B, w, b, h, oracle_factory=DenseReferenceOracle):
        self.n, self.d = len(A), len(w)
        assert 1 <= b <= self.d and h >= 1
        assert all(len(r) == self.d for r in A)
        assert len(B) == self.d and all(len(r) == self.n for r in B)
        self.A, self.B, self.w = copy_matrix(A), copy_matrix(B), list(w)
        self.b, self.h = b, h
        self.factory = oracle_factory
        self.stats = Counter()
        self._reset()

    def _reset(self):
        self.A0, self.B0, self.w0 = copy_matrix(self.A), copy_matrix(self.B), self.w[:]
        self.oracle = self.factory(self.A0, self.B0, self.w0)
        self.rows, self.cols = {}, {}
        self.dr = [[] for _ in range(self.n)]
        self.dc = [[] for _ in range(self.n)]
        self.dw = []
        self.local_count = self.weight_count = 0
        self.stats['snapshots'] += 1

    def _base_weight_query(self, i, j):
        if i in self.rows:
            return self.rows[i][j]
        if j in self.cols:
            return self.cols[j][i]
        z = self.oracle.query(i, j)
        # Python set for clarity; paper uses deterministic mark-and-clear array.
        for k in set(self.dr[i] + self.dc[j]):
            z += self.w0[k] * (self.A[i][k]*self.B[k][j]
                                - self.A0[i][k]*self.B0[k][j])
        return z

    def query(self, i, j):
        self.stats['queries'] += 1
        return self._base_weight_query(i, j) + sum(
            self.A[i][k]*self.B[k][j]*(self.w[k]-self.w0[k]) for k in set(self.dw))

    def _local_done(self):
        self.local_count += 1
        self.stats['local_updates'] += 1
        if self.local_count >= self.b*self.h:
            self.stats['local_rebuilds'] += 1
            self._reset()

    def set_a(self, i, k, v):
        delta = (v-self.A[i][k])*self.w0[k]
        self.A[i][k] = v
        if i in self.rows:
            for j in range(self.n):
                self.rows[i][j] += delta*self.B[k][j]
        for j, col in self.cols.items():
            col[i] += delta*self.B[k][j]
        if i not in self.rows:
            self.dr[i].append(k)
            if len(self.dr[i]) == self.b:
                row = [self._base_weight_query(i, j) for j in range(self.n)]
                self.rows[i] = row
                self.dr[i].clear()
                self.stats['row_promotions'] += 1
        self._local_done()

    def set_b(self, k, j, v):
        delta = (v-self.B[k][j])*self.w0[k]
        self.B[k][j] = v
        if j in self.cols:
            for i in range(self.n):
                self.cols[j][i] += delta*self.A[i][k]
        for i, row in self.rows.items():
            row[j] += delta*self.A[i][k]
        if j not in self.cols:
            self.dc[j].append(k)
            if len(self.dc[j]) == self.b:
                col = [self._base_weight_query(i, j) for i in range(self.n)]
                self.cols[j] = col
                self.dc[j].clear()
                self.stats['column_promotions'] += 1
        self._local_done()

    def set_w(self, k, v):
        self.w[k] = v
        self.dw.append(k)
        self.weight_count += 1
        self.stats['weight_updates'] += 1
        if self.weight_count >= self.b:
            self.stats['weight_rebuilds'] += 1
            self._reset()

    def check_invariants(self):
        assert len(self.dw) < self.b
        assert self.local_count < self.b*self.h
        assert len(self.rows)+len(self.cols) <= self.local_count//self.b
        for i in range(self.n):
            assert len(self.dr[i]) < self.b
            if i not in self.rows:
                assert all(self.A[i][k] == self.A0[i][k] or k in self.dr[i]
                           for k in range(self.d))
        for j in range(self.n):
            assert len(self.dc[j]) < self.b
            if j not in self.cols:
                assert all(self.B[k][j] == self.B0[k][j] or k in self.dc[j]
                           for k in range(self.d))
        for k in range(self.d):
            assert self.w[k] == self.w0[k] or k in self.dw
        for i, row in self.rows.items():
            for j, z in enumerate(row):
                assert z == sum(self.A[i][k]*self.w0[k]*self.B[k][j] for k in range(self.d))
        for j, col in self.cols.items():
            for i, z in enumerate(col):
                assert z == sum(self.A[i][k]*self.w0[k]*self.B[k][j] for k in range(self.d))


class RangeIndex:
    """Balanced interval tree with a MixedIndex at every node of length >= b."""
    class Node:
        def __init__(self, A, B, w, l, r, b, h):
            self.l, self.r = l, r
            self.index = MixedIndex([row[l:r] for row in A], B[l:r], w[l:r], b, h)
            self.children = []
            if r-l >= 2*b:
                m = (l+r)//2
                self.children = [RangeIndex.Node(A,B,w,l,m,b,h), RangeIndex.Node(A,B,w,m,r,b,h)]

        def update(self, typ, i, k, v):
            assert self.l <= k < self.r
            t = k-self.l
            if typ == 'a': self.index.set_a(i,t,v)
            elif typ == 'b': self.index.set_b(t,i,v)
            else: self.index.set_w(t,v)
            for child in self.children:
                if child.l <= k < child.r:
                    child.update(typ,i,k,v)

        def query(self, i,j,l,r):
            if r <= self.l or self.r <= l:
                return 0
            if l <= self.l and self.r <= r:
                return self.index.query(i,j)
            if not self.children:
                return sum(self.index.A[i][k-self.l]*self.index.w[k-self.l]*
                           self.index.B[k-self.l][j]
                           for k in range(max(l,self.l),min(r,self.r)))
            return sum(c.query(i,j,l,r) for c in self.children)

    def __init__(self,A,B,w,b,h):
        self.root = self.Node(A,B,w,0,len(w),b,h)
    def set_a(self,i,k,v): self.root.update('a',i,k,v)
    def set_b(self,k,j,v): self.root.update('b',j,k,v)
    def set_w(self,k,v): self.root.update('w',None,k,v)
    def query(self,i,j,l,r): return self.root.query(i,j,l,r)


class LaggedIndex:
    """Reference for the double-buffer schedule with all types of updates.

    A static build is atomic in this reference; simulated progress consumes
    one tick per update, with activation after b ticks. The paper's theorem
    instead runs bounded word-RAM steps per update on a frozen snapshot.
    """
    def __init__(self,A,B,w,b):
        self.A,self.B,self.w = copy_matrix(A),copy_matrix(B),list(w)
        self.b=b
        self.active = self._freeze()
        self.pending=None
        self.oldlog=[]
        self.newlog=[]
        self.stats=Counter()

    def _freeze(self):
        A,B,w=copy_matrix(self.A),copy_matrix(self.B),self.w[:]
        return A,B,w,DenseReferenceOracle(A,B,w)

    def _tick(self, event):
        self.newlog.append(event)
        self.stats['updates']+=1
        if len(self.newlog)==self.b:
            if self.pending is not None:
                self.active=self.pending
                self.stats['activations']+=1
            self.pending=self._freeze()
            self.oldlog,self.newlog=self.newlog,[]
            self.stats['builds']+=1

    def set_a(self,i,k,v):
        self.A[i][k]=v; self._tick(('a',i,k))
    def set_b(self,k,j,v):
        self.B[k][j]=v; self._tick(('b',j,k))
    def set_w(self,k,v):
        self.w[k]=v; self._tick(('w',None,k))
    def query(self,i,j):
        A0,B0,w0,oracle=self.active
        affected={k for typ,idx,k in self.oldlog+self.newlog
                  if typ=='w' or (typ=='a' and idx==i) or (typ=='b' and idx==j)}
        assert len(self.oldlog)+len(self.newlog)<2*self.b
        return oracle.query(i,j)+sum(self.A[i][k]*self.w[k]*self.B[k][j]-
                                     A0[i][k]*w0[k]*B0[k][j] for k in affected)
