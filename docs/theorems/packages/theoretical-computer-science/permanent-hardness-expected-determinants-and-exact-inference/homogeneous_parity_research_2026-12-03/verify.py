#!/usr/bin/env python3
"""Exact finite checks for the homogeneous parity paper, no third-party packages.
Gaussian integers are represented by integer pairs; probabilities use Fraction.
The large torus reduction is tested structurally and on small components, not
by enumerating all labels of a full-size tagged torus.
"""
from itertools import product, permutations, combinations
from fractions import Fraction
from collections import defaultdict
import json
import random


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def mul(x, y):
    return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])


def gprod(xs):
    z = (1, 0)
    for x in xs:
        z = mul(z, x)
    return z


def dot(x, y):
    z = (0, 0)
    for a, b in zip(x, y):
        z = add(z, mul(a, b))
    return z


PLUS = ((1,0),(-1,0),(0,1),(0,-1))
MINUS = ((1,0),(-1,0),(0,-1),(0,1))
ROOTS = {(1,0),(-1,0),(0,1),(0,-1)}
assert dot(PLUS, PLUS) == dot(MINUS, MINUS) == (0,0)
assert dot(PLUS, MINUS) == (4,0)
assert tuple(map(sum, zip(*PLUS))) == tuple(map(sum, zip(*MINUS))) == (0,0)


def incidences(n, edges):
    return [[k for k,e in enumerate(edges) if v in e] for v in range(n)]


def cycle_edges(n):
    return sorted({tuple(sorted((i,(i+1)%n))) for i in range(n)})


def torus_edges(L):
    # Vertex number i*L+j; edges are unordered but stored in a fixed order.
    E = set()
    for i,j in product(range(L), repeat=2):
        u = i*L+j
        for v in (i*L+(j+1)%L, ((i+1)%L)*L+j):
            E.add(tuple(sorted((u,v))))
    return sorted(E)


def tag_entry(coords, edges, inc, q, tables):
    """Coordinate of (6) without constructing the dense symmetric tensor."""
    blocks = [c//4 for c in coords]
    es = [b//q for b in blocks]
    if len(set(es)) != len(es):
        return (0,0)
    common = set(edges[es[0]])
    for e in es[1:]:
        common.intersection_update(edges[e])
    if len(common) != 1:
        return (0,0)
    v = next(iter(common))
    if set(es) != set(inc[v]):
        return (0,0)
    lab = {e: b%q for e,b in zip(es,blocks)}
    w = tables[v][tuple(lab[e] for e in inc[v])]
    z = gprod((PLUS if edges[e][0]==v else MINUS)[c%4]
              for c,e in zip(coords,es))
    return (z[0]*w,z[1]*w)


def tagged_sparse(n, edges, q, tables):
    inc = incidences(n,edges)
    d = len(inc[0]); assert all(len(I)==d for I in inc)
    out = {}
    for v in range(n):
        for a, weight in tables[v].items():
            if weight == 0:
                continue
            for p in permutations(range(d)):
                es = [inc[v][j] for j in p]
                labels = [a[j] for j in p]
                for slots in product(range(4),repeat=d):
                    coords = tuple(4*(e*q+x)+s for e,x,s in zip(es,labels,slots))
                    assert coords not in out  # uniqueness of nonzero summand
                    z = gprod((PLUS if edges[e][0]==v else MINUS)[s]
                              for e,s in zip(es,slots))
                    assert z in ROOTS
                    out[coords] = (weight*z[0],weight*z[1])
    return out


def check_centered_sparse(T, d):
    for leg in range(d):
        sums = defaultdict(lambda: (0,0))
        for a,w in T.items():
            key = a[:leg]+a[leg+1:]
            sums[key] = add(sums[key],w)
        assert all(w==(0,0) for w in sums.values())
    for a,w in T.items():
        # adjacent transpositions generate all leg permutations
        for i in range(d-1):
            b = list(a); b[i],b[i+1] = b[i+1],b[i]
            assert T[tuple(b)] == w


def hetero(n, edges, q, tables):
    inc = incidences(n,edges)
    ans = 0
    for a in product(range(q),repeat=len(edges)):
        w=1
        for v in range(n):
            w *= tables[v][tuple(a[e] for e in inc[v])]
        ans += w
    return ans


def homogeneous_gaussian(n,edges,Q,T):
    inc = incidences(n,edges)
    total=(0,0)
    for a in product(range(Q),repeat=len(edges)):
        z=gprod(T.get(tuple(a[e] for e in inc[v]),(0,0)) for v in range(n))
        total=add(total,z)
    return total


def count_aut(n, edges):
    E=set(edges)
    return sum(all(tuple(sorted((p[u],p[v]))) in E for u,v in edges)
               for p in permutations(range(n)))


def check_tag(n,edges,q,rng):
    inc=incidences(n,edges); d=len(inc[0]); Q=4*len(edges)*q
    tables=[{a:rng.randrange(-2,4) for a in product(range(q),repeat=d)} for _ in range(n)]
    T=tagged_sparse(n,edges,q,tables)
    check_centered_sparse(T,d)
    for a in product(range(Q),repeat=d):
        assert tag_entry(a,edges,inc,q,tables)==T.get(a,(0,0))
    target=hetero(n,edges,q,tables)
    factor=count_aut(n,edges)*4**len(edges)
    direct=homogeneous_gaussian(n,edges,Q,T)
    assert direct==(factor*target,0)
    return dict(vertices=n,edges=len(edges),q=q,Q=Q,automorphisms=count_aut(n,edges),
                heterogeneous=target,homogeneous=list(direct),nonzero_table_entries=len(T)),T


def permanent(X):
    return sum(intprod(X[i][p[i]] for i in range(len(X)))
               for p in permutations(range(len(X))))


def intprod(xs):
    p=1
    for x in xs: p*=x
    return p


def grid_state_sum(X):
    m=len(X)
    # enumerate only internal row/column edges, not exterior pins
    edges=[('h',i,j) for i in range(m) for j in range(m-1)]
    edges += [('v',i,j) for i in range(m-1) for j in range(m)]
    result=0
    for labels in product(range(2),repeat=len(edges)):
        a=dict(zip(edges,labels)); w=1
        for i,j in product(range(m),repeat=2):
            r0=0 if j==0 else a['h',i,j-1]
            r1=1 if j==m-1 else a['h',i,j]
            c0=0 if i==0 else a['v',i-1,j]
            c1=1 if i==m-1 else a['v',i,j]
            if r0==r1 and c0==c1: continue
            if (r0,r1,c0,c1)==(0,1,0,1): w*=X[i][j]
            else: w=0; break
        result+=w
    return result


def torus_permanent_tables(L,X):
    """Heterogeneous binary table on the torus, with exact exterior pins."""
    m=L-2; assert len(X)==m
    edges=torus_edges(L); inc=incidences(L*L,edges)
    lookup={e:k for k,e in enumerate(edges)}
    def eid(u,v): return lookup[tuple(sorted((u,v)))]
    square={i*L+j for i,j in product(range(1,m+1),repeat=2)}
    pins={k:0 for k,(u,v) in enumerate(edges) if not(u in square and v in square)}
    for i in range(1,m+1): pins[eid(i*L+m,i*L+(m+1))]=1
    for j in range(1,m+1): pins[eid(m*L+j,(m+1)*L+j)]=1
    tables=[]
    for v in range(L*L):
        i,j=divmod(v,L)
        T={}
        for a in product(range(2),repeat=4):
            e=dict(zip(inc[v],a))
            if v not in square:
                w=int(all(e[k]==pins[k] for k in inc[v]))
            else:
                rs=(e[eid(v,i*L+j-1)],e[eid(v,i*L+j+1)],
                    e[eid(v,(i-1)*L+j)],e[eid(v,(i+1)*L+j)])
                r0,r1,c0,c1=rs
                w=1 if r0==r1 and c0==c1 else X[i-1][j-1] if rs==(0,1,0,1) else 0
            T[a]=w
        tables.append(T)
    return edges,inc,tables,pins


def test_torus_automorphisms(L):
    E=torus_edges(L); ES=set(E)
    assert len(E)==2*L*L
    neigh=[set() for _ in range(L*L)]
    for u,v in E: neigh[u].add(v); neigh[v].add(u)
    for v,A in enumerate(neigh):
        assert len(A)==4
        sizes=sorted(len(neigh[a]&neigh[b]) for a,b in combinations(A,2))
        assert sizes==[1,1,2,2,2,2]
    aut=set()
    for a,b in product(range(L),repeat=2):
        for sw in (False,True):
            for s,t in product((-1,1),repeat=2):
                p=[]
                for i,j in product(range(L),repeat=2):
                    x,y=(j,i) if sw else (i,j)
                    p.append(((a+s*x)%L)*L+(b+t*y)%L)
                assert all(tuple(sorted((p[u],p[v]))) in ES for u,v in E)
                aut.add(tuple(p))
    assert len(aut)==8*L*L
    return len(aut)


def poly_mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c


def polynomial_contraction(n,edges,Q,T):
    inc=incidences(n,edges); c=[0]*(n+1)
    for a in product(range(Q),repeat=len(edges)):
        p=[1]
        for v in range(n):
            p=poly_mul(p,T.get(tuple(a[e] for e in inc[v]),(0,0)))
        for j,x in enumerate(p): c[j]+=x
    return c


def eval_i(c):
    powers=((1,0),(0,1),(-1,0),(0,-1))
    return tuple(sum(x*powers[k%4][j] for k,x in enumerate(c)) for j in (0,1))


def decode(J,C,n):
    M=2*C+1; out=[]
    for _ in range(n+1):
        digit=J%M
        if digit>C: digit-=M
        out.append(digit); J=(J-digit)//M
    assert J==0
    return out[::-1]


def check_packing(T,rng):
    n=3; E=cycle_edges(n); Q=4*len(E)*2
    # Check the exact polynomial in t on the tagged triangle.
    c=polynomial_contraction(n,E,Q,T)
    assert eval_i(c)==homogeneous_gaussian(n,E,Q,T)
    # General bound here uses numeric weights of magnitude <=3.
    C=(6**n)*(Q**len(E)); M=2*C+1
    F=sum(Fraction(x,M**k) for k,x in enumerate(c))
    # Actual promised likelihood for the triangle with centered two-leg rule.
    delta=Fraction(1,12)
    kappa=delta**n*F/Q**len(E)
    p=Fraction(1,2**n)*(1+kappa)
    J=(2**n*p-1)*M**n*Q**len(E)/delta**n; assert J.denominator==1
    assert decode(J.numerator,C,n)==c
    for _ in range(100):
        d=[rng.randint(-C,C) for _ in range(n+1)]
        packed=sum(x*M**(n-k) for k,x in enumerate(d))
        assert decode(packed,C,n)==d
    return dict(coefficients=c,evaluation_at_i=list(eval_i(c)),signed_radix_trials=101)


def small_periodic_graph(L):
    # Directed positive-coordinate edge IDs, preserving parallel edges at L=2.
    E=[]
    for i,j in product(range(L),repeat=2):
        E.append((i*L+j,i*L+(j+1)%L))
        E.append((i*L+j,((i+1)%L)*L+j))
    return E


def integer_table_Q3(rng):
    # b1=(1,0,-1), b2=(0,1,-1); random symmetric coordinates.
    b=((1,0,-1),(0,1,-1))
    coeff=[rng.randint(-2,2) for _ in range(5)]
    return {a:sum(coeff[sum(I)]*intprod(b[i][j] for i,j in zip(I,a))
                  for I in product(range(2),repeat=4))
            for a in product(range(3),repeat=4)}


def contraction_int(n,E,Q,W):
    inc=incidences(n,E)
    return sum(intprod(W[tuple(a[e] for e in inc[v])] for v in range(n))
               for a in product(range(Q),repeat=len(E)))


def matmul(A,B):
    n=len(A)
    return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def transfer_trace(L,Q,W):
    states=list(product(range(Q),repeat=L))
    R=[[sum(intprod(W[a[j],b[j],h[j-1],h[j]] for j in range(L)) for h in states)
        for b in states] for a in states]
    P=R
    for _ in range(1,L): P=matmul(P,R)
    return sum(P[i][i] for i in range(len(P)))


def check_distribution(rng):
    L=2; n=L*L; E=small_periodic_graph(L); inc=incidences(n,E); Q=3
    W=integer_table_Q3(rng)
    for a,w in W.items():
        assert all(W[p]==w for p in permutations(a))
    for a in product(range(Q),repeat=3): assert sum(W[(x,)+a] for x in range(Q))==0
    D=3*max(1,max(abs(w) for w in W.values()))
    sums={y:0 for y in product((-1,1),repeat=n)}
    k_num=0
    for a in product(range(Q),repeat=len(E)):
        v=[W[tuple(a[e] for e in inc[u])] for u in range(n)]
        k_num+=intprod(v)
        for y in sums:
            sums[y]+=intprod(D+b*x for b,x in zip(y,v))
    k=Fraction(k_num,D**n*Q**len(E))
    probs={y:Fraction(x,(2*D)**n*Q**len(E)) for y,x in sums.items()}
    for y,p in probs.items(): assert p==Fraction(1,2**n)*(1+k*intprod(y))
    for r in range(n):
        for I in combinations(range(n),r):
            for y in product((-1,1),repeat=r):
                assert sum(p for x,p in probs.items() if tuple(x[i] for i in I)==y)==Fraction(1,2**r)
    assert sum(abs(p-Fraction(1,2**n)) for p in probs.values())/2==abs(k)/2
    assert abs(k)<=Fraction(1,3)**n
    z=contraction_int(n,E,Q,W)
    assert z==k_num==transfer_trace(L,Q,W)
    # Saturating rank-one centered rule for Q=2.
    W2={a:(-1)**sum(a) for a in product(range(2),repeat=4)}
    assert contraction_int(n,E,2,W2)==2**len(E)
    assert transfer_trace(L,2,W2)==2**len(E)
    return dict(periodic_multigraph_side=L,Q=Q,vertices=n,integer_contraction=z,
                kappa=str(k),probability_sum=str(sum(probs.values())),
                checked_proper_marginal_assignments=sum(2**r*len(list(combinations(range(n),r))) for r in range(n)),
                sharpness_Q2=True)


def main():
    rng=random.Random(20261203)
    a,T=check_tag(3,cycle_edges(3),2,rng)
    b,_=check_tag(4,cycle_edges(4),1,rng)
    # A symmetric degree-four tag table on K5 checks coordinate uniqueness,
    # centering and symmetry at the degree used in the theorem.
    n=5; E=list(combinations(range(n),2)); inc=incidences(n,E)
    tables=[{(0,)*4: v+1} for v in range(n)]
    T4=tagged_sparse(n,E,1,tables); check_centered_sparse(T4,4)
    for coords,w in T4.items(): assert tag_entry(coords,E,inc,1,tables)==w
    perm_checks=[]
    for m in (1,2,3):
        for _ in range(5):
            X=[[rng.randint(-2,3) for j in range(m)] for i in range(m)]
            p=permanent(X); z=grid_state_sum(X); assert p==z
            perm_checks.append(dict(order=m,permanent=p))
    L=5; X=[[1 if i==j else rng.randrange(2) for j in range(3)] for i in range(3)]
    E,inc,tables,pins=torus_permanent_tables(L,X)
    # On the actual torus, enumerate free grid edges only and independently
    # evaluate all exterior and interior tables.
    free=[k for k in range(len(E)) if k not in pins]
    total=0
    for bits in product(range(2),repeat=len(free)):
        a0=dict(pins); a0.update(zip(free,bits))
        total+=intprod(tables[v][tuple(a0[e] for e in inc[v])] for v in range(L*L))
    assert total==permanent(X)
    # Sample nonzero tagged coordinates in this full-size construction,
    # plus their permutations; dense Q^4 table intentionally not allocated.
    samples=0
    for v in range(L*L):
        for labels,w in tables[v].items():
            if not w: continue
            for _ in range(3):
                coord=tuple(4*(2*e+l)+rng.randrange(4) for e,l in zip(inc[v],labels))
                z=tag_entry(coord,E,inc,2,tables); assert z in ROOTS
                for p in permutations(coord): assert tag_entry(p,E,inc,2,tables)==z
                # Centering: summing the four coordinates of a block kills it;
                # all other nonzero blocks also sum to zero. Test full leg sum.
                zsum=(0,0)
                for k in range(4*2*len(E)):
                    zsum=add(zsum,tag_entry((k,)+coord[1:],E,inc,2,tables))
                assert zsum==(0,0)
                samples+=1
    results={
      'status':'all exact checks passed',
      'gram':'Gaussian integer dot products (0,0), (0,0), (4,0)',
      'tag_direct_contractions':[a,b],
      'degree_four_sparse_tag_entries':len(T4),
      'grid_permanent_tests':perm_checks,
      'torus_permanent_test':dict(side=L,permanent=total,free_edges=len(free),tag_coordinate_samples=samples),
      'torus_automorphisms':{str(L):test_torus_automorphisms(L) for L in (5,6,7)},
      'packing':check_packing(T,rng),
      'distribution_and_transfer':check_distribution(rng),
      'scope':'Exact finite component checks, not a proof assistant or a verification of the imported circuit lower bounds.'}
    print(json.dumps(results,indent=2))

if __name__=='__main__': main()
