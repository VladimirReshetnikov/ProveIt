#!/usr/bin/env python3
"""Finite checks of the forest-counting reduction (Python standard library).

Not the fast contraction algorithm.  For small examples, realize the metadata
from valid marked configurations, independently construct sparse row tensors,
join their supports, and evaluate light column tensors.  The proof establishes
that un-realized metadata contribute zero; this test enumerator does not test
all syntactically possible metadata.  Thresholds may be deliberately reduced
to exercise heavy targets on tiny graphs.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
from random import Random


def rank_subset(pool, subset):
    """Zero-based lexicographic rank of a fixed-size subset."""
    positions = {e: i for i, e in enumerate(pool)}
    ids = sorted(positions[e] for e in subset)
    assert len(ids) == len(set(ids))
    rank, lo, k, N = 0, 0, len(ids), len(pool)
    for pos, j in enumerate(ids):
        for i in range(lo, j):
            rank += comb(N-i-1, k-pos-1)
        lo = j+1
    return rank


def unrank_subset(pool, k, rank):
    N = len(pool)
    if k < 0 or k > N or not 0 <= rank < comb(N, k):
        raise ValueError('invalid subset code')
    ans, lo = [], 0
    for pos in range(k):
        for j in range(lo, N):
            size = comb(N-j-1, k-pos-1) if N-j-1 >= k-pos-1 else 0
            if rank < size:
                ans.append(pool[j]); lo = j+1
                break
            rank -= size
        else:
            raise AssertionError('rank decoder exhausted pool')
    return tuple(ans)


def inversions(edges, order, distinct_rows=None):
    """Inversions in a set of pairs, optionally only across row blocks."""
    edges = sorted(edges, key=lambda e: order[e[0]])
    return sum(order[v] > order[y] and
               (distinct_rows is None or distinct_rows[u] != distinct_rows[x])
               for i, (u, v) in enumerate(edges) for x, y in edges[i+1:])


def blocks(seq, k):
    return tuple(tuple(seq[i:i+k]) for i in range(0, len(seq), k))


def block_map(bs):
    return {v:i for i, b in enumerate(bs) for v in b}


def parity_array(edges, ri, cj, r, c):
    p = [[0]*c for _ in range(r)]
    for u,v in edges:
        p[ri[u]][cj[v]] ^= 1
    return tuple(map(tuple, p))


def cross_sign(p):
    r, c = len(p), len(p[0])
    return (-1)**(sum(p[i][j]*p[k][l] for i in range(r) for k in range(i+1,r)
                      for j in range(c) for l in range(j)) % 2)


def acyclic(f):
    # Independent direct reachability check, not the cycle marking formula.
    for u in range(len(f)):
        seen = set()
        while u is not None:
            if u in seen:
                return False
            seen.add(u); u = f[u]
    return True


def indegrees(f):
    d = [0]*len(f)
    for v in f:
        if v is not None:
            d[v] += 1
    return tuple(d)


def valid_marks(f):
    n = len(f)
    for z in product((0,1), repeat=n):
        inc = [0]*n
        if any(z[u] and f[u] is None for u in range(n)):
            continue
        for u,v in enumerate(f):
            if z[u]: inc[v] += 1
        if tuple(inc) == z:
            yield z


def permutation_edges(f,z):
    return tuple((u, f[u] if z[u] else u) for u in range(len(f)))


class Instance:
    def __init__(self, n, E, allowed, stat, t, br, bc):
        self.n, self.E, self.allowed, self.stat = n, tuple(sorted(E)), allowed, stat
        self.t, self.br, self.bc = t, br, bc
        self.choices = [tuple([None]+[v for u,v in self.E if u==a]) for a in range(n)]

    def configurations(self):
        for f in product(*self.choices):
            d = indegrees(f)
            o = tuple(int(v is not None) for v in f)
            if all((o[u],d[u]) in self.allowed[u] for u in range(self.n)):
                yield f,o,d

    def degree_stat(self,o,d):
        return sum(self.stat(u,o[u],d[u]) for u in range(self.n))

    def direct(self):
        ans = Counter()
        for f,o,d in self.configurations():
            if acyclic(f): ans[self.degree_stat(o,d)] += 1
        return ans

    def signed(self):
        ans, marks = Counter(), 0
        for f,o,d in self.configurations():
            subtotal = 0
            for z in valid_marks(f):
                p = permutation_edges(f,z)
                subtotal += (-1)**(sum(z)+inversions(p,dict(enumerate(range(self.n)))))
                marks += 1
            assert subtotal == int(acyclic(f)), (f,subtotal)
            ans[self.degree_stat(o,d)] += subtotal
        return +ans, marks

    def layout(self,H):
        light = tuple(v for v in range(self.n) if v not in H)
        order = light+H
        R, C = blocks(order,self.br), blocks(light,self.bc)+tuple((h,) for h in H)
        cL = len(C)-len(H)
        ri, cj, ix = block_map(R), block_map(C), {v:i for i,v in enumerate(order)}
        pools = tuple(tuple(tuple(e for e in self.E if ri[e[0]]==i and cj[e[1]]==j)
                            for j in range(cL)) for i in range(len(R)))
        return R,C,cL,ri,cj,ix,pools

    def record(self,f,o,d,z):
        H = tuple(v for v in range(self.n) if d[v]>self.t)
        R,C,cL,ri,cj,ix,pools = self.layout(H)
        a = tuple(tuple(sum(f[u] is not None and cj[f[u]]==j for u in row)
                        for j in range(cL)) for row in R)
        hcount = tuple(tuple((sum(f[u]==h for u in row),sum(f[u]==h and z[u] for u in row))
                             for h in H) for row in R)
        hz = tuple((o[h],z[h]) for h in H)
        p = parity_array(permutation_edges(f,z),ri,cj,len(R),len(C))
        return H,a,hcount,hz,p

    def row_table(self, i, record, layout):
        # Independent sparse enumeration of row choices; keys are exactly the
        # block-pair rank + arc marks and per-light-vertex port bits.
        H,a,hcount,hz,p = record
        R,C,cL,ri,cj,ix,pools = layout
        row=R[i]; heavy_bits=dict(zip(H,hz)); lightrow=tuple(u for u in row if u not in H)
        table=Counter()
        for fvals in product(*(self.choices[u] for u in row)):
            f=dict(zip(row,fvals)); o={u:int(f[u] is not None) for u in row}
            if any(o[u]!=heavy_bits[u][0] for u in row if u in H): continue
            subsets=tuple(tuple(e for e in pools[i][j] if f[e[0]]==e[1]) for j in range(cL))
            if tuple(map(len,subsets))!=a[i]: continue
            if any(sum(f[u]==h for u in row)!=hcount[i][k][0] for k,h in enumerate(H)): continue
            for zv in product(*( (heavy_bits[u][1],) if u in H else (0,1) if o[u] else (0,) for u in row)):
                z=dict(zip(row,zv))
                if any(z[u]>o[u] for u in row): continue
                if any(sum(f[u]==h and z[u] for u in row)!=hcount[i][k][1] for k,h in enumerate(H)): continue
                edges=tuple((u,f[u] if z[u] else u) for u in row)
                p_here=tuple(sum(cj[v]==j for u,v in edges)%2 for j in range(len(C)))
                if p_here!=p[i]: continue
                key= (tuple((rank_subset(pools[i][j],ss),tuple(z[u] for u,v in ss))
                            for j,ss in enumerate(subsets)),tuple((o[u],z[u]) for u in lightrow))
                table[key]+=(-1)**(sum(z.values())+inversions(edges,ix))
        return {k:v for k,v in table.items() if v}

    def contract_record(self, record):
        H,a,hcount,hz,p=record
        R,C,cL,ri,cj,ix,pools=self.layout(H)
        # Check the same necessary metadata filters as the proof.
        assert len(H)*(self.t+1)<=self.n
        heavy_stat=0
        for k,h in enumerate(H):
            d=sum(row[k][0] for row in hcount); z=sum(row[k][1] for row in hcount)
            o,zh=hz[k]
            assert d>self.t and (o,d) in self.allowed[h] and z==zh and zh<=o
            heavy_stat += self.stat(h,o,d)
        for i,row in enumerate(R):
            assert sum(a[i])+sum(x for x,y in hcount[i])<=len(row)
        for j in range(cL):
            assert sum(a[i][j] for i in range(len(R)))<=self.t*len(C[j])
        row_tables=[self.row_table(i,record,(R,C,cL,ri,cj,ix,pools)) for i in range(len(R))]
        ans=Counter()
        for keys in product(*(tuple(t) for t in row_tables)):
            scalar=cross_sign(p); stat=heavy_stat
            for i,key in enumerate(keys): scalar*=row_tables[i][key]
            bits={}
            for i,row in enumerate(R):
                bits.update(zip((v for v in row if v not in H),keys[i][1]))
            for j,col in enumerate(C[:cL]):
                arcs=[]
                for i in range(len(R)):
                    rank,marks=keys[i][0][j]
                    ss=unrank_subset(pools[i][j],a[i][j],rank)
                    arcs.extend((u,v,z) for (u,v),z in zip(ss,marks))
                incoming=Counter(v for u,v,z in arcs)
                marked=Counter(v for u,v,z in arcs if z)
                if any(incoming[v]>self.t or (bits[v][0],incoming[v]) not in self.allowed[v]
                       or marked[v]!=bits[v][1] for v in col):
                    scalar=0; break
                edges=[(u,v) for u,v,z in arcs if z]+[(v,v) for v in col if not bits[v][1]]
                assert len(edges)==len(col)
                scalar*=(-1)**inversions(edges,ix,ri)
                stat+=sum(self.stat(v,bits[v][0],incoming[v]) for v in col)
            ans[stat]+=scalar
        return ans

    def network(self):
        records=set()
        for f,o,d in self.configurations():
            for z in valid_marks(f): records.add(self.record(f,o,d,z))
        ans=Counter()
        for record in records:
            ans.update(self.contract_record(record))
        assert all(x>=0 for x in ans.values())
        return +ans,len(records),sum(bool(r[0]) for r in records)


def test_rank():
    tests=0
    for N in range(12):
        pool=tuple(range(N))
        for k in range(N+1):
            for j,ss in enumerate(combinations(pool,k)):
                assert rank_subset(pool,ss)==j and unrank_subset(pool,k,j)==ss
                tests+=1
            for bad in (-1,comb(N,k)):
                try: unrank_subset(pool,k,bad)
                except ValueError: pass
                else: raise AssertionError('accepted bad rank')
    return tests


def test_sign():
    rng=Random(1201); tests=0
    for n in range(1,8):
        order=list(range(n)); rng.shuffle(order)
        ix={v:i for i,v in enumerate(order)}
        for pi in permutations(range(n)):
            R,C=blocks(order,rng.randrange(1,n+1)),blocks(order,rng.randrange(1,n+1))
            ri,cj=block_map(R),block_map(C); edges=list(enumerate(pi))
            I=sum(inversions([e for e in edges if e[0] in r],ix) for r in R)
            J=sum(inversions([e for e in edges if e[1] in c],ix,ri) for c in C)
            p=parity_array(edges,ri,cj,len(R),len(C))
            assert (-1)**inversions(edges,ix)==(-1)**(I+J)*cross_sign(p)
            tests+=1
    return tests


def main():
    print('subset rank/unrank checks:',test_rank())
    print('permutation block-sign checks:',test_sign())
    rng=Random(20261201); stats=Counter(); examples=[]
    root_stat=lambda v,o,d:1-o
    leaf_stat=lambda v,o,d:int(o+d==1)
    for n in range(1,6):
        allpairs={(o,d) for o in (0,1) for d in range(n)}
        # directed star inward: high selected in-degree and several heavy arcs
        # can map to identical row wires; outward star tests opposite direction.
        for E in [{(u,0) for u in range(1,n)}, {(0,u) for u in range(1,n)},
                  {(u,(u+1)%n) for u in range(n) if n>1}]:
            examples.append(Instance(n,E,[set(allpairs) for _ in range(n)],root_stat,1,2,2))
        for _ in range(10):
            E={(u,v) for u in range(n) for v in range(n) if u!=v and rng.random()<0.34}
            allowed=[{x for x in allpairs if rng.random()<0.78} for _ in range(n)]
            examples.append(Instance(n,E,allowed,leaf_stat,rng.choice((0,1,2)),rng.randint(1,3),rng.randint(1,3)))
    # Complete 4-vertex digraph, two-cycle and 3-cycle terms, all root
    # profiles. A 5-vertex star rooted at 0 with forced degree 4.
    examples.append(Instance(4,{(u,v) for u in range(4) for v in range(4) if u!=v},
                             [{(o,d) for o in (0,1) for d in range(4)} for _ in range(4)],root_stat,1,2,1))
    examples.append(Instance(5,{(u,0) for u in range(1,5)},[{(0,4)}]+[{(1,0)}]*4,leaf_stat,1,2,2))
    for inst in examples:
        direct=inst.direct(); signed,marks=inst.signed(); got,records,heavy=inst.network()
        assert direct==signed==got,(inst.n,inst.E,direct,signed,got)
        # Check exact coefficient recovery with the paper's precision formula.
        m=len(inst.E); q=(1+(m+inst.n-1)//inst.n).bit_length()
        modulus=1<<(inst.n*q+1)
        assert all(0<=v<modulus and v%modulus==v for v in got.values())
        stats.update(instances=1,marked_configurations=marks,metadata_records=records,heavy_records=heavy)
    print('forest network checks:',dict(stats))
    print('PASS: all direct, signed, and block-contraction profiles agree.')
    print('Scope: finite reduction tests only; imported fast contraction not implemented.')

if __name__=='__main__': main()
