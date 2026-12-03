#!/usr/bin/env python3
"""Exact reference compiler and verification for the acyclic-path algebra law.
Uses naive small matrix products; does not test asymptotically fast backends.
A path is (source vertex, tuple of arrow IDs), so parallel arrows are distinct.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from math import ceil, log2
import json
import random
from pathlib import Path


class Quiver:
    def __init__(self, weights, edges):
        self.d = tuple(weights)
        self.edges = tuple(edges)
        self.n = len(weights)
        assert self.n > 0 and all(d > 0 for d in self.d)
        # Topologically sorted vertex labels in this reference implementation.
        assert all(0 <= u < v < self.n for u, v in self.edges)
        self.out = [[] for _ in weights]
        self.inc = [[] for _ in weights]
        for e, (u, v) in enumerate(edges):
            self.out[u].append(e)
            self.inc[v].append(e)
        self.P = list(weights)
        self.S = list(weights)
        self.longest = list(weights)
        for v in range(self.n):
            for e in self.inc[v]:
                u, _ = self.edges[e]
                self.P[v] += self.P[u]
                self.longest[v] = max(self.longest[v], self.longest[u] + self.d[v])
        for u in reversed(range(self.n)):
            for e in self.out[u]:
                _, v = self.edges[e]
                self.S[u] += self.S[v]
        self.H = max(self.longest)
        self.D = sum(d*p for d, p in zip(self.d, self.P))
        self.paths = []
        def dfs(p):
            self.paths.append(p)
            for e in self.out[self.end(p)]:
                dfs((p[0], p[1] + (e,)))
        for v in range(self.n):
            dfs((v, ()))
        self.heavy = {e for e, (u, v) in enumerate(edges)
                      if 2*self.P[u] > self.P[v] and 2*self.S[v] > self.S[u]}
        outheavy = {self.edges[e][0]: e for e in self.heavy}
        inheavy = {self.edges[e][1]: e for e in self.heavy}
        assert len(outheavy) == len(inheavy) == len(self.heavy)
        self.chains = []
        for v in range(self.n):
            if v in inheavy:
                continue
            verts, arrows = [v], []
            while verts[-1] in outheavy:
                e = outheavy[verts[-1]]
                arrows.append(e)
                verts.append(self.edges[e][1])
            self.chains.append((tuple(verts), tuple(arrows)))
        assert sorted(v for vs, _ in self.chains for v in vs) == list(range(self.n))
        self.Hstar = max(sum(self.d[v] for v in vs) for vs, _ in self.chains)
        self.g = 1 + 2*(self.D.bit_length()-1)
        self.ell = 1 + (self.Hstar-1).bit_length()
        self.keys = [(p, a, b) for p in self.paths
                     for a in range(self.d[p[0]]) for b in range(self.d[self.end(p)])]
        assert len(self.keys) == self.D and len(set(self.keys)) == self.D
        self.pathset = set(self.paths)
        self.blocks = []
        self.coverage = Counter()
        self.xcounts, self.ycounts, self.zcounts = Counter(), Counter(), Counter()
        self.compile_blocks()

    def end(self, p):
        return self.edges[p[1][-1]][1] if p[1] else p[0]

    def join(self, a, b):
        assert self.end(a) == b[0]
        p = (a[0], a[1]+b[1])
        assert p in self.pathset
        return p

    def cut(self, p, j):
        a = (p[0], p[1][:j])
        b = (self.end(a), p[1][j:])
        return a, b

    @staticmethod
    def rectangles(lo, hi):
        if hi-lo == 1:
            return [((lo,), (lo,))]
        mid = (lo+hi)//2
        return [(tuple(range(lo, mid)), tuple(range(mid, hi)))] + \
            Quiver.rectangles(lo, mid) + Quiver.rectangles(mid, hi)

    def compile_blocks(self):
        for verts, arrows in self.chains:
            m = len(verts)
            entry, exit = {}, {}
            for i, v in enumerate(verts):
                entry[i] = [p for p in self.paths if self.end(p)==v and
                            (not p[1] or p[1][-1] not in self.heavy)]
                exit[i] = [p for p in self.paths if p[0]==v and
                           (not p[1] or p[1][0] not in self.heavy)]
            def segment(i, j):
                assert i <= j
                return (verts[i], arrows[i:j])
            rects = self.rectangles(0, m)
            # Reference implementation: inspect all rectangle pairs (small graphs only).
            for I, J1 in rects:
                for J2, K in rects:
                    J = tuple(sorted(set(J1).intersection(J2)))
                    if not J:
                        continue
                    rows = [(i, p, a) for i in I for p in entry[i]
                            for a in range(self.d[p[0]])]
                    inner = [(j, c) for j in J for c in range(self.d[verts[j]])]
                    cols = [(k, p, b) for k in K for p in exit[k]
                            for b in range(self.d[self.end(p)])]
                    X = [[(self.join(a, segment(i, j)), alpha, gamma)
                          for j, gamma in inner] for i, a, alpha in rows]
                    Y = [[(self.join(segment(j, k), b), gamma, beta)
                          for k, b, beta in cols] for j, gamma in inner]
                    Z = [[(self.join(self.join(a, segment(i, k)), b), alpha, beta)
                          for k, b, beta in cols] for i, a, alpha in rows]
                    self.blocks.append((X, Y, Z))
                    self.xcounts.update(key for row in X for key in row)
                    self.ycounts.update(key for row in Y for key in row)
                    self.zcounts.update(key for row in Z for key in row)
                    # Each path cut belongs to exactly one block, ignoring matrix indices.
                    for i in I:
                        for a in entry[i]:
                            for k in K:
                                for b in exit[k]:
                                    p = self.join(self.join(a, segment(i,k)),b)
                                    for j in J:
                                        self.coverage[(p,len(a[1])+j-i)] += 1

    def check_structure(self):
        D = self.D
        assert D >= self.H*(self.H+1)//2
        assert self.Hstar <= self.H <= self.g*self.Hstar
        assert self.H == max(sum(self.d[v] for v in [p[0]] +
                                 [self.edges[e][1] for e in p[1]]) for p in self.paths)
        for v in range(self.n):
            assert self.P[v] == sum(self.d[p[0]] for p in self.paths if self.end(p)==v)
            assert self.S[v] == sum(self.d[self.end(p)] for p in self.paths if p[0]==v)
        expected = Counter({(p,j): 1 for p in self.paths for j in range(len(p[1])+1)})
        assert self.coverage == expected
        assert set(self.xcounts) == set(self.ycounts) == set(self.zcounts) == set(self.keys)
        assert max(self.xcounts.values()) <= self.ell
        assert max(self.ycounts.values()) <= self.ell
        for (p, _, _), count in self.zcounts.items():
            runs = 1+sum(e not in self.heavy for e in p[1])
            assert runs <= self.g
            assert count <= runs*(2*self.ell-1)
        assert sum(self.xcounts.values()) <= D*self.ell
        assert sum(self.ycounts.values()) <= D*self.ell
        assert sum(self.zcounts.values()) <= D*self.g*(2*self.ell-1)
        assert all(len(Y) <= self.Hstar for X,Y,Z in self.blocks)
        return len(expected)

    @staticmethod
    def reduce(v, mod):
        return v % mod if mod else v

    def zero(self):
        return dict.fromkeys(self.keys, 0)

    def unit(self):
        return {key: int(not key[0][1] and key[1]==key[2]) for key in self.keys}

    def random(self, rng, mod=0):
        return {k:self.reduce(rng.randint(-4,4),mod) for k in self.keys}

    def multiply_reference(self, A, B, mod=0):
        C = self.zero()
        for p, alpha, beta in self.keys:
            val = 0
            for j in range(len(p[1])+1):
                a, b = self.cut(p,j)
                for gamma in range(self.d[self.end(a)]):
                    val += A[a,alpha,gamma]*B[b,gamma,beta]
            C[p,alpha,beta] = self.reduce(val, mod)
        return C

    def multiply(self, A, B, mod=0):
        C = self.zero()
        for X,Y,Z in self.blocks:
            for i,row in enumerate(X):
                for k,key in enumerate(Z[i]):
                    C[key] += sum(A[x]*B[Y[j][k]] for j,x in enumerate(row))
        return {key:self.reduce(v,mod) for key,v in C.items()}

    def add(self, A, B, mod=0):
        return {k:self.reduce(A[k]+B[k],mod) for k in self.keys}

    def inverse_unitriangular(self, A, mod=0):
        one = self.unit()
        assert all(A[k] == v for k,v in one.items() if not k[0][1])
        x = {k:self.reduce(one[k]-v,mod) for k,v in A.items()}
        L = max(len(p[1]) for p in self.paths)
        res = one
        for _ in range(L.bit_length()): # ceil(log2(L+1))
            res = self.multiply(res, self.add(one,x,mod),mod)
            x = self.multiply(x,x,mod)
        return res


def embedding_check(rng, mod, chainweights):
    """Embed three consecutive coordinate intervals in each independent chain."""
    edges, weights, starts = [], [], []
    for ds in chainweights:
        start = len(weights)
        starts.append(start)
        weights.extend(ds)
        edges.extend((v,v+1) for v in range(start, start+len(ds)-1))
    Q = Quiver(weights,edges)
    A,B = Q.zero(),Q.zero()
    entries = []
    for start, ds in zip(starts, chainweights):
        slots = [(start+i,a) for i,d in enumerate(ds) for a in range(d)]
        t = len(slots)//3
        assert t>=1
        def key(i,j):
            u,alpha = slots[i]
            v,beta = slots[j]
            assert u<=v
            path = (u, tuple(next(e for e,(x,y) in enumerate(edges) if (x,y)==(w,w+1))
                             for w in range(u,v)))
            return (path,alpha,beta)
        X = [[rng.randint(-3,3) for _ in range(t)] for _ in range(t)]
        Y = [[rng.randint(-3,3) for _ in range(t)] for _ in range(t)]
        for i in range(t):
            for j in range(t):
                A[key(i,t+j)] = Q.reduce(X[i][j],mod)
                B[key(t+i,2*t+j)] = Q.reduce(Y[i][j],mod)
                entries.append((key(i,2*t+j),Q.reduce(sum(X[i][k]*Y[k][j] for k in range(t)),mod)))
    C = Q.multiply(A,B,mod)
    assert all(C[k]==v for k,v in entries)
    assert all(C[k]==0 for k in C if k not in dict(entries))
    # Inversion witness must use positive-length paths for unitriangular test.
    if all(all(d==1 for d in ds) for ds in chainweights):
        one = Q.unit()
        inp = {k:Q.reduce(one[k]-A[k]-B[k],mod) for k in Q.keys}
        inv = Q.inverse_unitriangular(inp,mod)
        assert all(inv[k]==v for k,v in entries)
        assert Q.multiply_reference(inp,inv,mod)==one
    return len(entries)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',default='verification/report.json')
    args=parser.parse_args()
    rng=random.Random(20261202)
    stats=Counter()
    largest={'D':0,'H':0,'paths':0,'blocks':0}
    cases=[]
    # Every forward simple DAG on four vertices, with three weight profiles.
    edges=list(combinations(range(4),2))
    for mask in range(1<<len(edges)):
        es=[e for i,e in enumerate(edges) if mask>>i&1]
        for ds in [(1,1,1,1),(1,2,1,3),(3,1,2,2)]:
            cases.append((ds,es))
    # A single vertex, long chains, re-entry shortcuts, parallel arrows, diamonds.
    cases.extend([
        ([1],[]),([5],[]),([1]*22,[(i,i+1) for i in range(21)]),
        ([2,1,3,1,2,4],[(0,1),(1,2),(2,3),(3,4),(4,5),(0,3),(1,4)]),
        ([2,3,1,2],[(0,1),(0,1),(1,2),(1,2),(2,3),(0,3)]),
        ([1]*7,[(0,1),(0,2),(1,3),(2,3),(3,4),(3,5),(4,6),(5,6)])])
    for _ in range(100):
        n=rng.randint(2,9)
        ds=[rng.randint(1,3) for _ in range(n)]
        es=[]
        for u,v in combinations(range(n),2):
            if rng.random()<0.27:
                es.extend([(u,v)]*(2 if rng.random()<0.15 else 1))
        cases.append((ds,es))
    for ds,es in cases:
        Q=Quiver(ds,es)
        stats['quiver_weight_cases']+=1
        stats['exact_cut_assignments']+=Q.check_structure()
        stats['matrix_blocks_checked']+=len(Q.blocks)
        for k,v in [('D',Q.D),('H',Q.H),('paths',len(Q.paths)),('blocks',len(Q.blocks))]:
            largest[k]=max(largest[k],v)
        for mod in (0,2,3,7):
            A,B,C=Q.random(rng,mod),Q.random(rng,mod),Q.random(rng,mod)
            got=Q.multiply(A,B,mod)
            assert got==Q.multiply_reference(A,B,mod)
            assert Q.multiply(got,C,mod)==Q.multiply(A,Q.multiply(B,C,mod),mod)
            stats['product_checks']+=1
            stats['product_scalar_coordinates']+=Q.D
            stats['associativity_checks']+=1
            one=Q.unit()
            unitri={key: A[key] if key[0][1] else one[key] for key in Q.keys}
            inv=Q.inverse_unitriangular(unitri,mod)
            assert Q.multiply_reference(unitri,inv,mod)==one
            assert Q.multiply_reference(inv,unitri,mod)==one
            stats['two_sided_inverse_checks']+=1
    for mod in (0,2,3,7):
        for ds in [[[1]*h,[1]*(h+2)] for h in range(3,10)]+[[[6],[2,2,3]],[[1,5,2],[4,1,3]]]:
            stats['embedding_output_coordinates']+=embedding_check(rng,mod,ds)
            stats['direct_sum_embedding_checks']+=1
    result={'status':'PASS','seed':20261202,'arithmetic':'integers, F2, F3, F7',
            'counts':dict(stats),'maxima':largest,
            'scope':'finite exact identities, split partition, ledgers and embeddings; no fast backend or formal proof verification'}
    out=Path(args.output);out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
