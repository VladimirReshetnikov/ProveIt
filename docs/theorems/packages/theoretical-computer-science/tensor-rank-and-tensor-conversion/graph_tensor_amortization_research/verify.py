#!/usr/bin/env python3
"""Finite arithmetic/combinatorics checks, not a spectral or formal proof checker."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random
from collections import defaultdict
from pathlib import Path
import json

RNG=Random(20261203)
COUNTS=defaultdict(int)

def check(name, cond):
    if not cond:
        raise AssertionError(name)
    COUNTS[name]+=1

def edges(n):
    return list(combinations(range(n),2))

def matching_sets(n,k):
    def perfect(S):
        if not S:
            yield ()
            return
        u=S[0]
        for i,v in enumerate(S[1:],1):
            for tail in perfect(S[1:i]+S[i+1:]):
                yield ((u,v),)+tail
    for S in combinations(range(n),2*k):
        yield from perfect(S)

def forest_root_count(n, es):
    """Zero for a cycle; otherwise product of component sizes."""
    p=list(range(n)); sizes=[1]*n
    def root(i):
        while p[i]!=i:
            p[i]=p[p[i]]; i=p[i]
        return i
    for a,b in es:
        a,b=root(a),root(b)
        if a==b:
            return 0
        p[b]=a; sizes[a]+=sizes[b]
    return prod(sizes[i] for i in range(n) if p[i]==i)

def weight(es,w):
    return prod(w[e] for e in es)

def all_forests(n,k):
    for es in combinations(edges(n),k):
        z=forest_root_count(n,es)
        if z: yield es,z

def tree_sets(n,k):
    for es,_ in all_forests(n,k):
        if len(set(v for e in es for v in e))==k+1:
            yield es

def det(M):
    A=[list(map(Q,row)) for row in M]; n=len(A); ans=Q(1)
    for i in range(n):
        pivot=next((j for j in range(i,n) if A[j][i]),None)
        if pivot is None: return Q(0)
        if pivot!=i: A[pivot],A[i]=A[i],A[pivot]; ans=-ans
        v=A[i][i]; ans*=v
        for j in range(i+1,n):
            t=A[j][i]/v
            for k in range(i+1,n): A[j][k]-=t*A[i][k]
            A[j][i]=0
    return ans

def lap(n,w):
    A=[[0]*n for _ in range(n)]
    for (u,v),x in w.items():
        A[u][u]+=x; A[v][v]+=x; A[u][v]-=x; A[v][u]-=x
    return A

def principal_minor_sum(A,k):
    return sum(det([[A[i][j] for j in S] for i in S]) for S in combinations(range(len(A)),k))

def rooted_forest_sum(n,k,w):
    return sum(r*weight(es,w) for es,r in all_forests(n,k))

def tree_sum(n,w):
    A=lap(n,w)
    return det([r[:-1] for r in A[:-1]])

def feasible(n,d):
    for s in range(2,n+1):
        for S in combinations(range(n),s):
            if 4*sum(d[e] for e in combinations(S,2))>s*s:
                return False
    return all(0<=z<=1 for z in d.values())

def cut_table(n,bits):
    return {e:Q(bits[e[0]]!=bits[e[1]]) for e in edges(n)}

def mixed_table(n):
    cuts=[cut_table(n,[RNG.randrange(2) for _ in range(n)]) for _ in range(4)]
    return {e:sum(c[e] for c in cuts)/4 for e in edges(n)}

def constants(n,k,q,typ):
    a=Q(q+1,2); b=Q(q-1,q+1)
    if typ=='matching':
        C=prod(1+b/(n-2*j-1) for j in range(k))
        N=factorial(n)//(factorial(n-2*k)*2**k*factorial(k))
    elif typ=='tree':
        C=(1+b/k)**k; N=comb(n,k+1)*(k+1)**(k-1)
    else:
        C=(1+b/(n-1))**k; N=comb(n-1,k)*n**k
    return a,b,C,N

def balanced_match(m,q):
    return sum(Q(factorial(m)**2*q**(m-2*j),factorial(m-2*j)*4**j*factorial(j)**2) for j in range(m//2+1))

def matching_upper(m,q):
    return prod((q+1)*j-1 for j in range(1,m+1))

def record(x):
    if isinstance(x,Q): return str(x)
    return x

# 1. Exhaustive small counts and independent determinant identity checks.
for n in range(2,7):
    E=edges(n)
    for k in range(1,n//2+1):
        _,_,_,N=constants(n,k,2,'matching')
        check('matching cardinality',sum(1 for _ in matching_sets(n,k))==N)
    for k in range(1,n):
        _,_,_,Nt=constants(n,k,2,'tree')
        _,_,_,Nf=constants(n,k,2,'forest')
        check('tree cardinality',sum(1 for _ in tree_sets(n,k))==Nt)
        check('rooted forest cardinality',sum(r for _,r in all_forests(n,k))==Nf)
    for trial in range(3):
        w={e:RNG.randrange(1,7) for e in E}; A=lap(n,w)
        for k in range(1,n):
            check('rooted forest Cauchy-Binet identity',rooted_forest_sum(n,k,w)==principal_minor_sum(A,k))
        check('weighted matrix-tree identity',tree_sum(n,w)==sum(weight(es,w) for es in tree_sets(n,n-1)))

# 2. Average over vertex bits: for every small forest, all crossing patterns
# are equally frequent. Check exact cut expectation at q=2 and q=5.
for n in range(2,6):
    for k in range(1,n):
        for es,_ in all_forests(n,k):
            histogram=defaultdict(int)
            for bits in product(range(2),repeat=n):
                pat=tuple(bits[u]^bits[v] for u,v in es)
                histogram[pat]+=1
            check('forest crossing bits independent',len(histogram)==2**k and set(histogram.values())=={2**(n-k)})
            for q in (2,5):
                check('random cut mean',sum(v*q**sum(p) for p,v in histogram.items())==2**n*Q(q+1,2)**k)

# 3. Exact upper-bound checks on feasible rational tables, not asserted
# to be spectral. Choose q=16 so that quarter-step edge weights are integers.
for n in range(2,7):
    E=edges(n); tables=[mixed_table(n) for _ in range(10)]
    tables.append({e:Q(1,2) for e in E})
    if n<=4:
        for _ in range(40):
            d={e:Q(RNG.randrange(5),4) for e in E}
            if feasible(n,d): tables.append(d)
    for d in tables:
        check('outer feasibility',feasible(n,d))
        w={e:2**int(4*x) for e,x in d.items()}
        q=16; a=Q(q+1,2); b=Q(q-1,q+1)
        for s in range(2,n+1):
            for S in combinations(range(n),s):
                check('subset edge mean',sum(w[e] for e in combinations(S,2))<=comb(s,2)*a*(1+b/(s-1)))
        for k in range(1,n//2+1):
            _,_,C,N=constants(n,k,q,'matching')
            check('matching partition bound',sum(weight(es,w) for es in matching_sets(n,k))<=N*a**k*C)
        for k in range(1,n):
            _,_,C,N=constants(n,k,q,'forest')
            check('rooted forest partition bound',principal_minor_sum(lap(n,w),k)<=N*a**k*C)
            _,_,C,N=constants(n,k,q,'tree')
            total=0
            for S in combinations(range(n),k+1):
                remap={e:w[(S[e[0]],S[e[1]])] for e in edges(k+1)}
                total+=tree_sum(k+1,remap)
            check('tree partition bound',total<=N*a**k*C)

# 4. Balanced-cut witnesses, exact rational upper bounds and example data.
examples=[]
for n in (2,4,6,8,10):
    m=n//2
    for q in (2,3,7,64):
        w={e:q if (e[0]<m)!=(e[1]<m) else 1 for e in edges(n)}
        a,b,C,N=constants(n,m,q,'matching')
        z=balanced_match(m,q); upper=matching_upper(m,q)
        check('balanced matching explicit series',z==sum(weight(es,w) for es in matching_sets(n,m)))
        check('matching upper equivalent forms',upper==N*a**m*C)
        check('matching explicit lower-upper',max(q**m,N*a**m)<=z<=upper)
        for k in range(1,n):
            _,_,C,Nf=constants(n,k,q,'forest')
            h=comb(n-1,k)*(n*a)**k*(1+b*k/(n-1))
            check('balanced forest eigenvalue formula',h==principal_minor_sum(lap(n,w),k))
            check('balanced forest lower-upper',Nf*a**k<=h<=Nf*a**k*C)
            # e/2 < 11/8, a convenient rational upper check.
            check('forest uniform constant',Nf*a**k*C<=Q(11,8)*h)
        _,_,C,Nt=constants(n,n-1,q,'tree')
        h=q*(n*a)**(n-2); up=Nt*a**(n-1)*C
        check('balanced tree value',h==tree_sum(n,w))
        check('balanced tree uniform constant',h<=up<=Q(11,8)*h)
        if q in (2,64):
            examples.append({'n':n,'q':q,'matching_branches':factorial(2*m)//(2**m*factorial(m)),
                             'matching_balanced_lower':record(z),'matching_upper':upper,
                             'tree_branches':Nt,'tree_balanced_lower':record(h),'tree_upper':record(up)})

# 5. Sampling proof algebra: Maclaurin for sampling without replacement,
# grid count and rounding exponents. These are finite checks of inequalities,
# not experiments estimating the true spectral rank.
for M in range(1,10):
    for _ in range(10):
        y=[Q(RNG.randrange(1,21),10) for _ in range(M)]
        for N in range(1,M+1):
            meanprod=sum(prod(z) for z in combinations(y,N))/comb(M,N)
            check('without-replacement moment inequality',meanprod<=(sum(y)/M)**N)
for n in range(2,9):
    for k in range(1,n):
        for q in (2,3,5,17,64,1000):
            L=k*(q-1).bit_length(); D=comb(n,2); B=D*L.bit_length()
            check('grid rounding multiplicative bound',q**k<=2**L)
            check('grid cardinality bound',(L+1)**D<=2**B)
            d=mixed_table(n)
            rounded={e:Q((L*x).numerator//(L*x).denominator,L) for e,x in d.items()}
            check('downward grid closure',feasible(n,rounded))
            check('grid coordinate error',all(0<=d[e]-rounded[e]<Q(1,L) for e in d))

# 6. Odd-cycle certificate on cut mixtures (pseudometrics) and exact K4.
for ell in (3,5,7,9):
    cycle=[tuple(sorted((i,(i+1)%ell))) for i in range(ell)]
    for _ in range(50):
        d=mixed_table(ell)
        eps=max(1-d[e] for e in cycle)
        check('odd cycle deficit',eps>=Q(1,2*ell-1))
        for i in range(ell-2):
            u,v,w=i,i+1,i+2
            check('adjacent mass inequality',Q(1,2)*(d[(u,v)]+d[(v,w)])+Q(1,4)*d[(u,w)]<=1)
for q in (2,3,16):
    M=list(matching_sets(4,2)); best=0
    for bits in product(range(2),repeat=4):
        z=sum(q**sum(bits[u]!=bits[v] for u,v in es) for es in M)
        best=max(best,z)
    check('K4 exact witness',best==2*q*q+1)

# 7. Explicit compatible one-factorization for n=2m, m even.
def one_factor_even(m):
    # Vertices 0,...,m-2 cyclic; m-1 fixed. Each round is a perfect matching.
    for r in range(m-1):
        yield [(r,m-1)]+[tuple(sorted(((r+i)%(m-1),(r-i)%(m-1)))) for i in range(1,m//2)]
for m in (2,4,6,8,10):
    cross=[[(i,m+(i+j)%m) for i in range(m)] for j in range(m)]
    internal=[F+[(u+m,v+m) for u,v in F] for F in one_factor_even(m)]
    family=cross+internal
    check('one-factorization partition',sorted(e for F in family for e in F)==edges(2*m))
    check('perfect matching per branch',all(len(set(v for e in F for v in e))==2*m for F in family))
    for q in (2,4,10):
        score=sum(q**sum((u<m)!=(v<m) for u,v in F) for F in family)
        check('one-factorization sharp cut',score==m*q**m+(m-1))

out={'status':'passed','assertions':sum(COUNTS.values()),'checks':dict(sorted(COUNTS.items())),
     'example_certificates':examples,
     'scope':'Exact finite arithmetic and combinatorial identities only. No computation of unknown spectral points; no verification of Input M or formal proof.'}
Path(__file__).with_name('verification.json').write_text(json.dumps(out,indent=2)+'\n')
print(f"PASS: {out['assertions']:,} assertions in {len(COUNTS)} categories")
for name,count in sorted(COUNTS.items()): print(f'{count:6d}  {name}')
print('Wrote verification.json (exact lower witnesses and conditional upper bounds).')
