#!/usr/bin/env python3
"""Exhaustive finite checks of the reduction, NOT the fast contraction algorithm.

Standard library only. The reference code evaluates the compiled factorization
by explicit enumeration, so its runtime is intentionally exponential.
"""
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from math import comb, prod, factorial
from random import Random
import json


def det(A):
    """Independent recursive Laplace determinant; [] is the empty square."""
    n = len(A)
    if n == 0:
        return 1
    assert all(len(row) == n for row in A)
    if n == 1:
        return A[0][0]
    return sum((-1)**j * A[0][j] * det([row[:j]+row[j+1:] for row in A[1:]])
               for j in range(n) if A[0][j])


def minor(A, rows, cols):
    return (det([[A[i][j] for j in cols] for i in rows])
            if len(rows) == len(cols) else 0)


def rank_subset(N, subset):
    """Zero-based lexicographic rank of an increasing subset of [0,N)."""
    ans, prev, a = 0, -1, len(subset)
    for i, u in enumerate(subset):
        for v in range(prev+1, u):
            ans += comb(N-v-1, a-i-1)
        prev = u
    return ans


def unrank_subset(N, a, rank):
    """Decode, or return None for unused rank codewords."""
    if not 0 <= rank < comb(N, a):
        return None
    out, prev = [], -1
    for i in range(a):
        for v in range(prev+1, N):
            num = comb(N-v-1, a-i-1) if N-v-1 >= a-i-1 else 0
            if rank < num:
                out.append(v)
                prev = v
                break
            rank -= num
        else:
            raise AssertionError('unrank failed')
    return tuple(out)


def bits_required(N, a):
    return (comb(N, a)-1).bit_length()


def inversions(pairs):
    """Pairs (row-order, column-order), distinct in both orders."""
    return sum((x-u)*(y-v) < 0 for i,(x,y) in enumerate(pairs)
               for u,v in pairs[i+1:])


def split_sign(pairs, rb, cb):
    """Three-part sign; rb/cb assign order ranks to consecutive blocks."""
    I = J = 0
    a = Counter((rb[x], cb[y]) for x,y in pairs)
    for i,(x,y) in enumerate(pairs):
        for u,v in pairs[i+1:]:
            if (x-u)*(y-v) >= 0:
                continue
            if rb[x] == rb[u]: I += 1
            elif cb[y] == cb[v]: J += 1
    K = sum(v*w for (i,j),v in a.items() for (h,k),w in a.items()
            if i < h and j > k)
    assert I+J+K == inversions(pairs)
    return (-1)**(I+J+K)


def record_arrays(cells, rowcap, colcap, R):
    """Enumerate exactly the necessary metadata inequalities of Theorem 3.2."""
    capsR, capsC = list(rowcap), list(colcap)
    arr = [0]*len(cells)
    def rec(k, budget):
        if k == len(cells):
            yield tuple(arr)
            return
        i,j,pool = cells[k]
        for a in range(min(len(pool), capsR[i], capsC[j], budget)+1):
            arr[k] = a
            capsR[i] -= a
            capsC[j] -= a
            yield from rec(k+1, budget-a)
            capsR[i] += a
            capsC[j] += a
    yield from rec(0, R)


def decode_records(cells, rec):
    """Enumerate valid rank strings. Invalid codewords contribute zero."""
    ranges = [range(1 << bits_required(len(pool), a)) for (_,_,pool),a in zip(cells,rec)]
    for codes in product(*ranges):
        decoded = []
        for (_,_,pool),a,code in zip(cells,rec,codes):
            ids = unrank_subset(len(pool), a, code)
            if ids is None:
                break
            decoded.extend(pool[i] for i in ids)
        else:
            yield decoded


def local_signed_weight(selected, rb, cb, rec, cells):
    """Evaluate row/column factors and external record sign separately."""
    pairs = [(i,j) for i,j,_ in selected]
    I = J = 0
    for k,(x,y) in enumerate(pairs):
        for u,v in pairs[k+1:]:
            if (x-u)*(y-v) < 0:
                if rb[x] == rb[u]: I += 1
                elif cb[y] == cb[v]: J += 1
    K = sum(a*b for (i,j,_),a in zip(cells,rec)
            for (h,k,_),b in zip(cells,rec) if i<h and j>k)
    assert I+J+K == inversions(pairs)
    return (-1)**(I+J+K)*prod(v for _,_,v in selected)


def make_cells(entries, rb, cb):
    pools = defaultdict(list)
    for i,j,v in entries:
        if v: pools[(rb[i],cb[j])].append((i,j,v))
    return [(i,j,sorted(pool)) for (i,j),pool in sorted(pools.items())]


def combine_matrices(matrices):
    """Explicit dimensions permit zero-row and zero-column matrices."""
    entries, nr, nc, dims = [], 0, 0, []
    for r,c,A in matrices:
        assert len(A)==r and all(len(row)==c for row in A)
        dims.append((nr,nc,r,c))
        entries += [(nr+i,nc+j,A[i][j]) for i in range(r) for j in range(c) if A[i][j]]
        nr += r
        nc += c
    return entries,nr,nc,dims


def direct_masked(matrices, assignments, accept, masks, weights):
    ans = 0
    for x in assignments:
        if accept(x):
            z = weights(x)
            for (_,_,A),(rs,cs) in zip(matrices,masks(x)):
                z *= minor(A,rs,cs)
            ans += z
    return ans


def compiled_masked(matrices, assignments, accept, masks, weights, B, modulus=None):
    """Record-first brute contraction, evaluating masks at each primary x.

    The Boolean gate/copy chains are not needed here because the truth-table
    functions already assign each mask uniquely. Tests explicitly exercise all
    matching choices, metadata, rank decoding, row/column checks, and signs.
    """
    entries,nr,nc,dims = combine_matrices(matrices)
    rb = [i//B for i in range(nr)]
    cb = [j//B for j in range(nc)]
    rowcap = [rb.count(i) for i in sorted(set(rb))]
    colcap = [cb.count(j) for j in sorted(set(cb))]
    cells = make_cells(entries,rb,cb)
    R = sum(min(r,c) for r,c,_ in matrices)
    terms = []
    for x in assignments:
        if not accept(x): continue
        rr, cc = set(),set()
        for (ro,co,r,c),(rs,cs) in zip(dims,masks(x)):
            rr.update(ro+i for i in rs); cc.update(co+j for j in cs)
        terms.append((rr,cc,weights(x)))
    ans=0
    for record in record_arrays(cells,rowcap,colcap,R):
        for selected in decode_records(cells,record):
            rows=[i for i,_,_ in selected]; cols=[j for _,j,_ in selected]
            if len(set(rows))!=len(rows) or len(set(cols))!=len(cols): continue
            # Distinctness is the local active-mask 0/1 condition.
            w=local_signed_weight(selected,rb,cb,record,cells)
            for rr,cc,v in terms:
                if set(rows)==rr and set(cols)==cc:
                    ans += w*v
                    if modulus: ans %= modulus
    return ans if modulus is None else ans%modulus


def full_row_weights_for_cut(A, n, cut, b, required, forbidden):
    """One determinant copy, given a cut. Returns the signed weight per set.

    The shared-column tensor of the full compiler compares the selected sets
    across copies in every interval; joining these tables implements exactly
    that equality test. This reference enumeration is not an efficient DP.
    """
    r=len(A); k=(r+b-1)//b
    assert len(cut)==k-1
    ends=tuple(cut)+(n-1,) # zero-based inclusive endpoints
    rb=[i//b for i in range(r)]
    cb=[next(j for j,e in enumerate(ends) if i<=e) for i in range(n)]
    rowcap=[rb.count(i) for i in range(k)]
    colcap=[b]*(k-1)+[r-(k-1)*b]
    entries=[(i,j,v) for i,row in enumerate(A) for j,v in enumerate(row) if v]
    cells=make_cells(entries,rb,cb)
    out=defaultdict(int)
    for record in record_arrays(cells,rowcap,colcap,r):
        if sum(record)!=r: continue
        for selected in decode_records(cells,record):
            rows=[i for i,_,_ in selected]; cols=[j for _,j,_ in selected]
            if set(rows)!=set(range(r)) or len(set(cols))!=r: continue
            S=frozenset(cols)
            if not set(cut)<=S or not required<=S or forbidden&S: continue
            if [sum(cb[j]==h for j in S) for h in range(k)]!=colcap: continue
            out[tuple(sorted(S))] += local_signed_weight(selected,rb,cb,record,cells)
    return out


def rank_compiled_common(As,b,required=frozenset(),forbidden=frozenset(),H=frozenset()):
    r,n=len(As[0]),len(As[0][0]); k=(r+b-1)//b
    profile=Counter()
    seen={}
    for cut in combinations(range(n-1),k-1):
        tables=[full_row_weights_for_cut(A,n,cut,b,required,forbidden) for A in As]
        if not tables: continue
        common=set(tables[0]).intersection(*[set(T) for T in tables[1:]])
        for S in common:
            assert tuple(S[i*b-1] for i in range(1,k)) == cut
            assert S not in seen
            seen[S]=cut
            weight=prod(T[S]**2 for T in tables)
            profile[len(set(S)&H)] += weight
    return [profile[i] for i in range(r+1)]


def direct_common(As,required=frozenset(),forbidden=frozenset(),H=frozenset()):
    r,n=len(As[0]),len(As[0][0]); p=[0]*(r+1)
    for S in combinations(range(n),r):
        if not required<=set(S) or forbidden&set(S): continue
        p[len(set(S)&H)] += prod(minor(A,list(range(r)),list(S))**2 for A in As)
    return p


def bounded_polynomial(delta):
    # coefficients in y=x^2 of D-product(j^2-y)
    coeff=[1]
    for a in range(1,delta+1):
        out=[0]*(len(coeff)+1)
        for i,v in enumerate(coeff): out[i]+=a*a*v; out[i+1]-=v
        coeff=out
    D=factorial(delta)**2
    Q=[-v for v in coeff]; Q[0]+=D
    return D,Q


def make_cactus(partition, n, dummy_count):
    """Produce simple cactus with all labels 0..n+dummy_count-1."""
    E={}; next_vertex=0; dummy=n; prev_exit=None
    for block in partition:
        assert block
        labels=list(block)
        while len(labels)<3:
            labels.append(dummy); dummy+=1
        start=prev_exit
        if start is None: start=next_vertex; next_vertex+=1
        vertices=[start]+list(range(next_vertex,next_vertex+len(labels)-1))
        next_vertex+=len(labels)-1
        for k,label in enumerate(labels): E[label]=(vertices[k],vertices[(k+1)%len(vertices)])
        prev_exit=vertices[1] # distinct from previous articulation vertex
        tail=vertices[-1]    # nonarticulation vertex of end cycle
    while dummy<n+dummy_count:
        E[dummy]=(tail,next_vertex); tail=next_vertex; next_vertex+=1; dummy+=1
    assert set(E)==set(range(n+dummy_count))
    assert len(set(tuple(sorted(e)) for e in E.values()))==len(E)
    deg=Counter(v for e in E.values() for v in e)
    assert max(deg.values())<=4
    return next_vertex,E


def tree(V,E,labels):
    if len(labels)!=V-1: return False
    parent=list(range(V))
    def find(x):
        while parent[x]!=x: x=parent[x]
        return x
    for label in labels:
        a,b=map(find,E[label])
        if a==b: return False
        parent[a]=b
    return True


def incidence(V,E,root):
    rows=[i for i in range(V) if i!=root]
    return [[int(E[j][1]==i)-int(E[j][0]==i) for j in sorted(E)] for i in rows]


def run():
    rng=Random(20261202); counts=Counter()
    for N in range(11):
        for a in range(N+1):
            for code,S in enumerate(combinations(range(N),a)):
                assert rank_subset(N,S)==code and unrank_subset(N,a,code)==S
                counts['rank_codes']+=1
            for invalid in range(comb(N,a),1<<bits_required(N,a)):
                assert unrank_subset(N,a,invalid) is None
                counts['invalid_rank_codes']+=1
    for N in range(1,9):
        for _ in range(12):
            perm=list(range(N)); rng.shuffle(perm)
            for B in (1,2,3,max(1,N)):
                rb=[i//B for i in range(N)]; cb=rb
                for x in product((0,1),repeat=N):
                    pairs=[(i,perm[i]) for i in range(N) if x[i]]
                    assert split_sign(pairs,rb,cb)==(-1)**inversions(pairs)
                    counts['sign_subsets']+=1
    for _ in range(85):
        matrices=[]
        for j in range(rng.randint(1,3)):
            r,c=rng.randint(0,3),rng.randint(0,3)
            A=[[rng.choice([-2,-1,0,0,0,1,2]) for _ in range(c)] for _ in range(r)]
            matrices.append((r,c,A))
        assignments=list(product((0,1),repeat=3))
        # Random fixed mask truth table; this deliberately includes nonsquares,
        # all-empty masks, and unrelated row/column selection circuits.
        table={x:[([i for i in range(r) if rng.randrange(2)],
                   [i for i in range(c) if rng.randrange(2)]) for r,c,_ in matrices] for x in assignments}
        table[(0,0,0)]=[([],[]) for _ in matrices]
        accept=lambda x: x!=(1,1,1)
        weights=lambda x: (-3 if x[1] else 2)*(1+x[0])
        direct=direct_masked(matrices,assignments,accept,table.__getitem__,weights)
        for B in (1,2,3):
            assert compiled_masked(matrices,assignments,accept,table.__getitem__,weights,B)==direct
            assert compiled_masked(matrices,assignments,accept,table.__getitem__,weights,B,256)==direct%256
            counts['masked_compiler_checks']+=2
    for _ in range(60):
        r=rng.randint(1,3); n=rng.randint(r,r+3)
        As=[[[rng.choice([-1,0,0,1]) for _ in range(n)] for _ in range(r)] for _ in range(rng.randint(1,3))]
        required=frozenset(j for j in range(n) if rng.randrange(9)==0)
        forbidden=frozenset(j for j in range(n) if j not in required and rng.randrange(9)==0)
        H=frozenset(j for j in range(n) if rng.randrange(2))
        want=direct_common(As,required,forbidden,H)
        for b in range(1,r+1):
            assert rank_compiled_common(As,b,required,forbidden,H)==want
            counts['rank_common_profile_checks']+=1
    for d in range(1,9):
        D,Q=bounded_polynomial(d)
        assert Q[0]==0
        for z in range(-d,d+1):
            assert sum(c*z**(2*i) for i,c in enumerate(Q))==D*bool(z)
            counts['bounded_minor_values']+=1
        # One-hot choices over several factors, including inactive copies.
        for zs in product(range(-min(d,2),min(d,2)+1),repeat=3):
            total=sum(prod(Q[h]*z**(2*h) for h,z in zip(hs,zs))
                      for hs in product(range(1,d+1),repeat=len(zs)))
            assert total==D**len(zs)*all(z!=0 for z in zs)
            counts['bounded_minor_products']+=1
    # Cactus reduction: a 3x3 bipartite example and random 3-partite triples.
    examples=[]
    labels=[(0,0),(0,1),(1,0),(1,2),(2,1),(2,2)]
    examples.append((labels,2,3))
    for _ in range(20):
        triples=[x for x in product(range(2),repeat=3) if rng.randrange(2)]
        if all(any(x[d]==i for x in triples) for d in range(3) for i in range(2)):
            examples.append((triples,3,2))
    for labels,t,part in examples:
        n=len(labels)
        partitions=[[tuple(j for j,e in enumerate(labels) if e[d]==i) for i in range(part)] for d in range(t)]
        D=max(sum(max(0,3-len(block)) for block in P) for P in partitions)
        graphs=[make_cactus(P,n,D) for P in partitions]
        N=n+D; all_labels=set(range(N))
        expected=actual=0
        for S in combinations(range(n),part):
            expected+=all(len(set(S)&set(block))==1 for P in partitions for block in P)
            actual+=all(tree(V,E,all_labels-set(S)) for V,E in graphs)
            counts['cactus_candidate_checks']+=1
        assert expected==actual
        counts['cactus_instances']+=1
    # Rooted forest incidence identity on random small graphs and all roots.
    for _ in range(20):
        V=rng.randint(1,5)
        es=[e for e in combinations(range(V),2) if rng.randrange(2)]
        E=dict(enumerate(es)); A=[[int(v==i)-int(u==i) for u,v in es] for i in range(V)]
        for b in product((0,1),repeat=len(es)):
            T=[j for j,z in enumerate(b) if z]
            parent=list(range(V))
            def find(x):
                while parent[x]!=x: x=parent[x]
                return x
            acyclic=True
            for j in T:
                u,v=map(find,E[j]); acyclic &= u!=v; parent[u]=v
            components=set(map(find,range(V)))
            for bits in product((0,1),repeat=V):
                roots=[i for i,z in enumerate(bits) if z]
                expected=acyclic and all(sum(find(x)==c for x in roots)==1 for c in components)
                got=minor(A,[i for i in range(V) if not bits[i]],T)**2
                assert got==expected
                counts['incidence_minor_checks']+=1
    result={'status':'PASS','seed':20261202,'checks':dict(sorted(counts.items())),
            'scope':'Exact finite identities only; no implementation of imported fast contraction.'}
    print(json.dumps(result,indent=2))
    return result

if __name__=='__main__': run()
