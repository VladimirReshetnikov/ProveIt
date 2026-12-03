"""Exact reference for BranchClique. Standard library only.

Uses persistent segment-tree adjacency and resumable *classical* checkpoint
construction. Tests the indexing and scheduling, not the fast-MM exponent.
Diagnostic charges/counters are not part of the production data structure.
"""
from dataclasses import dataclass
from itertools import combinations
from typing import Optional

@dataclass(frozen=True, slots=True)
class Node:
    left: Optional['Node'] = None
    right: Optional['Node'] = None
    value: int = 0


def read(t, lo, hi, i):
    if t is None:
        return 0
    if hi - lo == 1:
        return t.value
    mid = (lo + hi) // 2
    return read(t.left, lo, mid, i) if i < mid else read(t.right, mid, hi, i)


def write(t, lo, hi, i, value):
    if hi - lo == 1:
        return Node(value=value) if value else None
    mid = (lo + hi) // 2
    left, right = (t.left, t.right) if t else (None, None)
    if i < mid:
        left = write(left, lo, mid, i, value)
    else:
        right = write(right, mid, hi, i, value)
    return Node(left, right) if left is not None or right is not None else None


@dataclass(frozen=True, slots=True)
class Version:
    parent: Optional[int]
    edit: Optional[tuple[int, int, int]]  # unordered edge, signed increment
    graph: Optional[Node]
    total: int


class Job:
    def __init__(self, gen=None, steps=0, horizon=1, data=None, ready=False):
        self.gen = gen
        self.budget = max(1, (steps + horizon - 1) // horizon)
        self.horizon = horizon
        self.data = data
        self.ready = ready
        self.chunks = 0
        self.steps = 0

    def run_chunk(self):
        assert not self.ready
        self.chunks += 1
        for _ in range(self.budget):
            self.steps += 1
            try:
                next(self.gen)
            except StopIteration as stop:
                self.data = stop.value
                self.gen = None
                self.ready = True
                break
        assert self.chunks <= self.horizon
        if self.chunks == self.horizon:
            assert self.ready, 'job missed its deadline'


class BranchClique:
    def __init__(self, n, b, k, initial=None):
        if n < 1 or b < 1 or k < 1:
            raise ValueError('positive dimensions and radii required')
        self.n, self.b, self.k = n, b, k
        root = None
        if initial is not None:
            if len(initial) != n or any(len(row) != n for row in initial):
                raise ValueError('bad matrix dimensions')
            if any(initial[i][i] != 0 or any(initial[i][j] != initial[j][i]
                   for j in range(n)) for i in range(n)):
                raise ValueError('expected symmetric zero-diagonal matrix')
            for i, j in combinations(range(n), 2):
                if initial[i][j]:
                    root = write(root, 0, n*n, i*n+j, initial[i][j])
        self.versions = [Version(None, None, root, 0)]
        self.global_jobs = [None]
        self.local_jobs = [{}]
        self.charged_global = set()
        self.charged_local = [set() for _ in range(n)]
        self.stats = dict(global_started=0, local_started=0, global_finished=0,
                          local_finished=0, chunks=0, potential_queries=0,
                          max_log=0, max_dirty=0, max_update_chunks=0)
        if root is None:
            # Implicit all-zero tensor, not n^3 storage.
            self.global_jobs[0] = Job(data={}, ready=True)
        else:
            job = self._new_job(0, None, 1)
            job.run_chunk()
            self.global_jobs[0] = job
            total6 = sum(self.weight(0, u, v)*job.data[u][1][v]
                         for u, v in combinations(range(n), 2))
            assert total6 % 6 == 0
            self.versions[0] = Version(None, None, root, total6//6)

    def _validate_pair(self, u, v):
        if not (0 <= u < self.n and 0 <= v < self.n) or u == v:
            raise ValueError('expected distinct valid vertices')
        return (u,v) if u < v else (v,u)

    def weight(self, ver, u, v):
        if u == v:
            return 0
        u,v = (u,v) if u < v else (v,u)
        return read(self.versions[ver].graph, 0, self.n*self.n, u*self.n+v)

    def count(self, ver):
        return self.versions[ver].total

    def fork(self, ver):
        return ver

    def _builder(self, ver, anchor):
        """Resumable classical backend. One yield per scalar inner-loop step."""
        n = self.n
        B = []
        for i in range(n):
            row = []
            for j in range(n):
                row.append(self.weight(ver,i,j))
                yield
            B.append(row)
        data = {}
        for u in (range(n) if anchor is None else (anchor,)):
            T, H = [], []
            for v in range(n):
                row = []
                for x in range(n):
                    val = 0
                    for y in range(n):
                        val += B[u][y]*B[v][y]*B[x][y]
                        yield
                    row.append(val)
                val = 0
                for x in range(n):
                    val += B[u][x]*B[v][x]*row[x]
                    yield
                assert val % 2 == 0
                H.append(val//2)
                T.append(tuple(row))
            data[u] = (tuple(T), tuple(H))
        return data

    def _new_job(self, ver, anchor, h):
        n = self.n
        # Includes StopIteration call; all loops above have exact counts.
        steps = n*n + (n if anchor is None else 1)*(n**3+n*n) + 1
        return Job(self._builder(ver, anchor), steps, h)

    def _nearest(self, ver, anchor, ready_only=False):
        """Nearest mark on one clock. For local clocks global READY marks count."""
        path = []
        p = ver
        while True:
            g = self.global_jobs[p]
            if g is not None and (g.ready or (anchor is None and not ready_only)):
                return p,g,path
            if anchor is not None:
                job = self.local_jobs[p].get(anchor)
                if job is not None and (job.ready or not ready_only):
                    return p,job,path
            path.append(p)
            p = self.versions[p].parent
            assert p is not None

    def _advance(self, ver, anchor):
        h = self.b if anchor is None else self.k
        a,job,path = self._nearest(ver,anchor)
        positives = path if anchor is None else [p for p in path
                if anchor in self.versions[p].edit[:2]]
        distance = len(positives)
        assert distance <= 2*h
        if not job.ready:
            # Called only on positive-weight insertions.
            job.run_chunk()
            self.stats['chunks'] += 1
            if job.ready:
                key = 'global_finished' if anchor is None else 'local_finished'
                self.stats[key] += 1
            else:
                assert distance < 2*h
                return
        if distance != 2*h:
            return
        # Parent of the oldest of the last h positive edges.
        midpoint = self.versions[positives[h-1]].parent
        assert midpoint is not None and midpoint != a
        charge = set(positives[:h])
        ledger = self.charged_global if anchor is None else self.charged_local[anchor]
        assert len(charge) == h and not (charge & ledger)
        ledger.update(charge)
        newjob = self._new_job(midpoint,anchor,h)
        if anchor is None:
            assert self.global_jobs[midpoint] is None
            self.global_jobs[midpoint] = newjob
            self.stats['global_started'] += 1
        else:
            assert anchor not in self.local_jobs[midpoint]
            self.local_jobs[midpoint][anchor] = newjob
            self.stats['local_started'] += 1

    def _select(self, ver, u, v):
        """Newest READY mark usable by either endpoint, plus edit suffix."""
        path = []
        p = ver
        while True:
            g = self.global_jobs[p]
            if g is not None and g.ready:
                return p,g,u,path
            for anchor in (u,v):
                job = self.local_jobs[p].get(anchor)
                if job is not None and job.ready:
                    return p,job,anchor,path
            path.append(p)
            p = self.versions[p].parent
            assert p is not None

    def potential(self, ver, u, v):
        u,v = self._validate_pair(u,v)
        a,job,anchor,path = self._select(ver,u,v)
        assert len(path) < 3*self.b
        # T row is indexed by the OTHER endpoint if checkpoint is local.
        other = v if anchor == u else u
        if a == 0 and not job.data:  # empty-root sentinel
            H = 0
            tvalue = lambda x: 0
        else:
            T, Hs = job.data[anchor]
            H = Hs[other]
            tvalue = lambda x: T[other][x]
        def s(p,x):
            return self.weight(p,u,x)*self.weight(p,v,x)
        # Sorting rather than hash tables suffices in the proven algorithm.
        dirty = []
        global_term = 0
        for p in path:
            i,j,delta = self.versions[p].edit
            global_term += delta*s(ver,i)*s(ver,j)
            if i in (u,v): dirty.append(j)
            if j in (u,v): dirty.append(i)
        dirty.sort()
        diff = []
        prev = None
        for x in dirty:
            if x == prev: continue
            prev = x
            d = s(ver,x)-s(a,x)
            if d: diff.append((x,d))
        assert len(diff) < 6*self.k
        self.stats['potential_queries'] += 1
        self.stats['max_log'] = max(self.stats['max_log'],len(path))
        self.stats['max_dirty'] = max(self.stats['max_dirty'],len(diff))
        cross = sum(d*tvalue(x) for x,d in diff)
        quadratic = sum(dx*dy*self.weight(a,x,y)
                        for (x,dx),(y,dy) in combinations(diff,2))
        return H + cross + quadratic + global_term

    def assign(self, ver, u, v, value):
        u,v = self._validate_pair(u,v)
        old = self.weight(ver,u,v)
        if value == old:
            return ver
        delta = value-old
        total = self.count(ver) + delta*self.potential(ver,u,v)
        root = write(self.versions[ver].graph,0,self.n*self.n,u*self.n+v,value)
        new = len(self.versions)
        self.versions.append(Version(ver,(u,v,delta),root,total))
        self.global_jobs.append(None)
        self.local_jobs.append({})
        before = self.stats['chunks']
        self._advance(new,None)
        self._advance(new,u)
        self._advance(new,v)
        used = self.stats['chunks']-before
        assert used <= 3
        self.stats['max_update_chunks'] = max(self.stats['max_update_chunks'],used)
        return new

    def toggle(self,ver,u,v):
        old = self.weight(ver,u,v)
        if old not in (0,1):
            raise ValueError('toggle requires binary weight')
        return self.assign(ver,u,v,1-old)

    def audit(self):
        """Expensive invariant/charge check, deliberately outside public bounds."""
        T = len(self.versions)-1
        assert len(self.charged_global) == self.b*self.stats['global_started'] <= T
        assert sum(map(len,self.charged_local)) == self.k*self.stats['local_started'] <= 2*T
        for v in range(T+1):
            for anchor,h in [(None,self.b)]+[(u,self.k) for u in range(self.n)]:
                for ready_only,limit in [(False,2*h),(True,3*h)]:
                    _,_,path = self._nearest(v,anchor,ready_only)
                    d = len(path) if anchor is None else sum(anchor in self.versions[p].edit[:2] for p in path)
                    assert d < limit, (v,anchor,ready_only,d,limit)
        jobs = [j for j in self.global_jobs[1:] if j is not None]
        local = [j for a in self.local_jobs for j in a.values()]
        assert len(jobs) == self.stats['global_started']
        assert len(local) == self.stats['local_started']
        assert sum(j.ready for j in jobs) == self.stats['global_finished']
        assert sum(j.ready for j in local) == self.stats['local_finished']
        assert all(j.chunks <= j.horizon for j in jobs+local)
        return dict(self.stats, versions=T, pending_global=sum(not j.ready for j in jobs),
                    pending_local=sum(not j.ready for j in local))
