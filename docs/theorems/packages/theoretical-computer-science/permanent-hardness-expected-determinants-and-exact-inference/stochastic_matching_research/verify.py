from reference import *
from itertools import permutations
from random import Random
from time import perf_counter

rng=Random(20261202)

def direct_perm(X):
    return sum(prod(X[i][j] for i,j in enumerate(s)) for s in permutations(range(len(X))))


def test_pointwise(n,k,masks):
    cutoff,_=error_parameters(n,k)
    checked=0; differences=0
    for mask in masks:
        N=neighbors(n,mask)
        d=deficiency(n,mask)
        assert d==local_def(n,range(2*n),N)
        z=truncated_graph(n,mask,k)
        if z!=d:
            assert n*n-mask.bit_count()>=cutoff
            differences+=1
        # Exact identity for arbitrary h, below the claimed degree cutoff.
        if n*n-mask.bit_count()<cutoff:
            for h in (lambda x:int(x>=1),lambda x:int(x>=2),lambda x:x*x):
                assert truncated_graph(n,mask,k,h)==h(d)
        checked+=1
    return checked,differences


def main():
    t0=perf_counter()
    for n,k in ((3,1),(4,1)):
        a,b=test_pointwise(n,k,range(1<<(n*n)))
        print(f'Exhaustive pointwise Hall/Taylor check: n={n}, k={k}, graphs={a}, nonzero errors={b}')
    for n,k in ((5,2),(8,3),(12,3)):
        masks=[rng.getrandbits(n*n) for _ in range(500)]
        # Deliberately sample dense graphs with variable failure counts as well.
        for _ in range(500):
            bad=rng.sample(range(n*n),rng.randrange(n*n+1))
            masks.append(((1<<(n*n))-1)^sum(1<<i for i in bad))
        a,b=test_pointwise(n,k,masks)
        print(f'Seeded pointwise checks: n={n}, k={k}, graphs={a}, nonzero errors={b}')
    for n,k in ((3,1),(4,1),(5,2),(7,3)):
        # On the rectangle restriction, exact answer is the probability all fail.
        q=[[F(0) for j in range(n)] for i in range(n)]
        for i in range(k+1):
            for j in range(n-k):
                q[i][j]=F(1,3)
        expected=F(1,3)**((k+1)*(n-k))
        assert local_approximation(q,k)==0
        # n=7,k=3 uses 16 non-deterministic edges, feasible exhaustive check.
        assert exact_observable(q)==expected
        assert exact_observable(q,lambda d:int(d>=1))==expected
        print(f'Sharpness rectangle: n={n}, k={k}, first error degree={(k+1)*(n-k)}, exact={expected}')
    # Inhomogeneous interior instances; compare local enumeration to independent
    # expected truncated graph sum, and the explicit k=1 formula.
    n=3; k=1
    for trial in range(4):
        q=[[F(rng.randint(3,4),12) for j in range(n)] for i in range(n)]
        a=local_approximation(q,k); b=first_order(q)
        assert a==b
        # Independent direct averaging of the truncated function over every graph.
        total=F(0)
        for mask in range(1<<(n*n)):
            weight=prod((1-q[i][j]) if mask>>(i*n+j)&1 else q[i][j]
                        for i in range(n) for j in range(n))
            total+=weight*truncated_graph(n,mask,k)
        assert total==a
        true=exact_observable(q)
        print(f'Interior heterogeneous case {trial+1}: exact D={true}, A_1={a}, relerr={float(abs(a-true)/true):.6g}')
    # Independent inhomogeneous k=2 example, with some deterministic edges to
    # keep the exhaustive backend small. Compute Z and A in two distinct ways.
    n=5; k=2
    uncertain=set(rng.sample(range(n*n),12))
    q=[[F(rng.randint(1,4),12) if i*n+j in uncertain else F(0) for j in range(n)] for i in range(n)]
    for h in (lambda d:d,lambda d:int(d>=1),lambda d:int(d>=2)):
        a=local_approximation(q,k,h)
        uncertain_list=sorted(uncertain)
        forced=((1<<(n*n))-1)^sum(1<<e for e in uncertain)
        z=F(0)
        for status in product((0,1),repeat=len(uncertain_list)):
            mask=forced; weight=F(1)
            for e,p in zip(uncertain_list,status):
                i,j=divmod(e,n)
                if p:
                    mask|=1<<e; weight*=1-q[i][j]
                else:
                    weight*=q[i][j]
            z+=weight*truncated_graph(n,mask,k,h)
        assert a==z
    print('k=2 exact neighborhood-enumeration vs direct average: 3 observables passed')
    for X in ([[1,1],[1,1]],[[1,0],[1,1]],[[0,0],[1,1]],[[F(1,2),1],[F(2,3),F(3,4)]],[[1,0,1],[0,1,1],[1,1,0]]):
        assert permanent_via_deficiency(X)==direct_perm(X)
    print('Permanent coefficient and universal-row reduction: 5 exact matrix tests passed')
    X=[[1,1],[1,1]]
    assert permanent_via_deficiency(X,box_def_survival)==direct_perm(X)
    print('Two-stage interpolation exclusively inside the strict dense probability box: passed')
    print('All finite checks passed. These checks do not verify the imported circuit lower bound.')
    print(f'Elapsed seconds: {perf_counter()-t0:.2f}')

if __name__=='__main__': main()
