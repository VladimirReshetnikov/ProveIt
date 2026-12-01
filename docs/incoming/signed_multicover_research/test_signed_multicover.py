from itertools import combinations, product
from random import Random
from signed_multicover import *


def brute(n, rows, demands):
    out = []
    for bits in product((0,1), repeat=n):
        S = {i+1 for i,b in enumerate(bits) if b}
        def feasible(T):
            return all(len(T.intersection(A)) >= r for A,r in zip(rows,demands))
        if feasible(S) and all(not feasible(S-{i}) for i in S):
            out.append(bits)
    return out


def check(n, rows, demands, detailed=False):
    truth = brute(n, rows, demands)
    N,E,O = compile_instance(n, rows, demands)
    R = max(demands, default=1)
    assert N <= 3*n + 5*len(rows)
    assert max(map(len,E+O), default=0) <= max(3,R+2)
    got = dpll_count(N,E)-dpll_count(N,O)
    assert got == len(truth), (n,rows,demands,got,truth)
    if detailed:
        for k in range(n+1):
            assert count(n,rows,demands,size=k) == sum(sum(x)==k for x in truth)
        for r, x in enumerate(truth):
            assert unrank(n,rows,demands,r) == x
        for bits in product((0,1), repeat=n):
            assert count(n,rows,demands,prefix=bits) == int(bits in truth)
    return len(truth)


if __name__ == '__main__':
    rng = Random(20261201)
    graphs = 0
    for n in range(5):
        edges = list(combinations(range(1,n+1),2))
        for mask in range(1 << len(edges)):
            rows = graph_rows(n,[e for i,e in enumerate(edges) if mask>>i&1])
            check(n,rows,[1]*n,detailed=(n<=3))
            graphs += 1
    for _ in range(16):
        n=5
        edges=[e for e in combinations(range(1,n+1),2) if rng.randrange(2)]
        rows=graph_rows(n,edges)
        check(n,rows,[1]*n)
        graphs+=1
    cases=0
    for _ in range(72):
        n=rng.randrange(0,6); m=rng.randrange(0,6)
        rows=[{i for i in range(1,n+1) if rng.randrange(2)} for _ in range(m)]
        demands=[rng.randrange(1,4) for _ in rows]
        check(n,rows,demands,detailed=cases<10)
        cases+=1
    # Explicit nontrivial demands, repeated rows, uncovered elements, empty system.
    for n,rows,rs in [(4,[{1,2,3,4},{1,2,3}],[2,1]),(4,[{1,2,3},{1,2,3}],[2,2]),(3,[],[]),(3,[set()],[1]),(4,[{1,2,3,4}],[3])]:
        check(n,rows,rs,True); cases+=1
    # Exponentially many solutions, without listing in the reduction.
    for q in range(1,3):
        edges=[(3*i+a,3*i+b) for i in range(q) for a,b in [(1,2),(1,3),(2,3)]]
        assert check(3*q,graph_rows(3*q,edges),[1]*(3*q))==3**q
    print(f'PASS: {graphs} graph instances; {cases} multicover instances; 2 disjoint-triangle instances.')
    print('Checked signed CNF counts against independent brute-force minimality, variable/width bounds,')
    print('and cardinality counts, full-prefix projections and lexicographic unranking on selected instances.')
    print('The reference DPLL is not a performance test of the imported subexponential oracle.')
