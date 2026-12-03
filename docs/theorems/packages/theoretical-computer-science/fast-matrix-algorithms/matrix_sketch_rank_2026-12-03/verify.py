#!/usr/bin/env python3
"""Finite checks for the matrix-sketch rank manuscript. Python standard library only.
Checks combinatorial reductions and exact algebra; not a tensor-rank oracle.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product, combinations, permutations
from math import log, exp, factorial, ceil, sqrt, isclose
import json, random

rng = random.Random(20261203)
checks = Counter()

def require(ok, category):
    assert ok, category
    checks[category] += 1

def omega(x,y,z):
    x,y,z=sorted((x,y,z), reverse=True)
    if not z: return x+y
    return x+y+max(0,(x+y)*z-x*y)**2/(4*x*y*z)

def entropy(counts):
    total=sum(counts)
    return -sum((c/total)*log(c/total) for c in counts if c)

def rref(rows, n):
    M=[list(map(Q,r)) for r in rows]; pivot=[]; h=0
    for j in range(n):
        i=next((i for i in range(h,len(M)) if M[i][j]),None)
        if i is None: continue
        M[i],M[h]=M[h],M[i]; d=M[h][j]; M[h]=[x/d for x in M[h]]
        for i in range(len(M)):
            if i!=h and M[i][j]:
                d=M[i][j]; M[i]=[x-d*y for x,y in zip(M[i],M[h])]
        pivot.append(j);h+=1
        if h==len(M): break
    return M[:h],pivot

def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def transpose(A): return list(map(list,zip(*A)))

def dot(a,b): return sum(x*y for x,y in zip(a,b))

def reshape(a, cols): return [a[i:i+cols] for i in range(0,len(a),cols)]

def flatten(M): return [x for row in M for x in row]

def rectangle(D):
    I={i for i,j in D}; J={j for i,j in D}
    return len(I)==len(J) and len(D)==len(I)*len(J)

# Exact checks of the analytic formula (rational logarithmic weights).
for b in range(1,9):
    for s2 in range(1,2*b+1):
        B=Q(b); s=Q(s2); x0=s/2
        base=omega(x0,B,x0)
        require(base==B+s/2+s*s/(16*B),'exact balanced exponent')
        for i in range(21):
            x=max(Q(0),s-B)+(min(s,B)-max(Q(0),s-B))*Q(i,20)
            z=s-x; w=omega(x,B,z)
            require(w>=base and ((w==base)==(x==z)), 'strict balance')
for _ in range(3000):
    u=tuple(Q(rng.randrange(0,21),5) for _ in range(3)); v=tuple(Q(rng.randrange(0,21),5) for _ in range(3))
    w=tuple(x+y for x,y in zip(u,v))
    require(omega(*w)<=omega(*u)+omega(*v),'subadditivity sample')
    require(omega(*w)>=omega(*u),'coordinate monotonicity sample')
    require(omega(*w)-omega(*u)<=sum(v),'one-Lipschitz sample')
for a in range(1,12):
  for b in (1,2,5,11):
    for c in range(1,12):
      for r in range(1,a*c+1):
        s=log(r); x=min(min(s,log(a)),max(max(0,s-log(c)),s/2)); z=s-x
        p=min(a,ceil(exp(x)-1e-10)); q=min(c,ceil(exp(z)-1e-10))
        require(p*q>=r and p<=a and q<=c,'rectangle rounding')
        lo=omega(x,log(b),z); hi=omega(log(p),log(b),log(q))
        require(-1e-10<=hi-lo<=log(p*q/r)+1e-10,'finite sandwich')

# Exhaust all coordinate patterns in 3x3. Use marginal entropies to check
# strictness, not a numerical computation of the unknown tensor rank.
pattern_summary=[]; B=log(3); cells=list(product(range(3),repeat=2))
for r in range(1,10):
    tight=0; minimum_gap=None
    for tup in combinations(cells,r):
        D=set(tup); s=log(r)
        hI=entropy(Counter(i for i,j in D).values()); hK=entropy(Counter(j for i,j in D).values())
        xlo=max(0,s-hK); xhi=min(s,hI)
        require(xlo<=xhi+1e-10,'entropy feasible interval')
        base=B+s/2+s*s/(16*B)
        stronger=max(omega(xlo,B,s-xlo),omega(xhi,B,s-xhi))
        gap=stronger-base; eq=abs(gap)<1e-10
        require(eq==rectangle(D),'coordinate rigidity certificate')
        if eq: tight+=1
        else: minimum_gap=gap if minimum_gap is None else min(minimum_gap,gap)
    pattern_summary.append(dict(r=r,certified_equal=tight,min_positive_log_gap=minimum_gap))

# Torus pivot degeneration in exact arithmetic, including arbitrary dense spaces.
# In RREF, all coefficients before the pivot vanish; the weight difference
# in the polynomial family is therefore nonnegative. We additionally verify
# the transformed contractions at a nonzero t by direct multiplication.
for _ in range(150):
    a,b,c=[rng.randint(2,4) for _ in range(3)]; r=rng.randint(1,a*c)
    order=rng.choice([list(product(range(a),range(c))),[(i,k) for k in range(c) for i in range(a)]])
    R,piv=rref([[rng.randint(-3,3) for _ in order] for _ in range(r)],a*c)
    A=[[Q(rng.randint(-4,4)) for _ in range(b)] for _ in range(a)]
    Bm=[[Q(rng.randint(-4,4)) for _ in range(c)] for _ in range(b)]; AB=mm(A,Bm)
    if order[1][0]==0: u=[i*c for i in range(a)]; v=list(range(c))
    else: u=list(range(a)); v=[k*a for k in range(c)]
    weights=[u[i]+v[k] for i,k in order]
    t=Q(2)
    A1=[[x*t**u[i] for x in row] for i,row in enumerate(A)]
    B1=[[x*t**v[k] for k,x in enumerate(row)] for row in Bm]
    A1B1=mm(A1,B1)
    for row,p in zip(R,piv):
        constant=[]; direct=Q(0)
        for l,(i,k) in enumerate(order):
            if row[l]:
                d=weights[l]-weights[p]
                require(d>=0,'polynomial degeneration no poles')
                if d==0:constant.append((i,k,row[l]))
                direct+=row[l]*t**d*AB[i][k]
        require(constant==[(*order[p],Q(1))],'coordinate limit')
        require(direct==sum(row[l]*A1B1[i][k] for l,(i,k) in enumerate(order))/t**weights[p], 'torus action identity')

# Joint type regularity, independent hashing, representative selection,
# covering by permutations, and exact equality of the resulting coefficient tensors.
examples=[([(0,0),(0,1),(1,0)], [1,1,1]), ([(0,0),(1,0),(1,1),(2,1)], [1,2,1,1]),
          ([(0,0),(1,1),(2,2)],[1,1,1]), ([(0,0),(0,1),(1,0),(1,1)],[1,1,1,1]),
          ([(0,0),(0,1),(0,2)],[1,1,1])]
certificates=[]
for D,counts in examples:
    m=sum(counts); E=[]
    for seq in product(range(len(D)),repeat=m):
        if [seq.count(j) for j in range(len(D))]!=counts:continue
        E.append((tuple(D[j][0] for j in seq),tuple(D[j][1] for j in seq)))
    rows=sorted({i for i,k in E}); cols=sorted({k for i,k in E}); N=len(E)
    denom=1
    for c in counts:denom*=factorial(c)
    require(N==factorial(m)//denom,'joint multinomial')
    require(len(set(Counter(i for i,k in E).values()))==1,'row biregularity')
    require(len(set(Counter(k for i,k in E).values()))==1,'column biregularity')
    for p in range(1,min(len(rows),7)+1):
      for q in range(1,min(len(cols),7)+1):
        if p*q>N:continue
        best=None
        for _ in range(100):
            f={i:rng.randrange(p) for i in rows}; g={k:rng.randrange(q) for k in cols}
            bucket=defaultdict(list)
            for i,k in E:bucket[f[i],g[k]].append((i,k))
            J=sum(len(v)**2 for v in bucket.values())
            if best is None or J<best[0]:best=(J,bucket,f,g)
        J,bucket,f,g=best; S=set(bucket)
        require(J*p*q<=4*N*N,'collision bound witness')
        require(len(S)*4>=p*q,'occupied bucket density')
        reps={ij:edges[0] for ij,edges in bucket.items()}
        # Check that the map sends each selected original edge to one target cell,
        # all other edge basis vectors to zero, independently for every inner index.
        coeff=Counter()
        for cell,(i,k) in reps.items():
            for j in range(2): coeff[f[i],j,g[k]]+=1
        require(coeff==Counter({(i,j,k):1 for i,k in S for j in range(2)}),'hash tensor restriction')
        # Greedily find a cover; random trial search is only a finite check.
        uncovered=set(product(range(p),range(q))); covered=Counter(); trials=0
        cap=1+ceil(log(p*q)/log(4/3))
        while uncovered:
            candidates=[]
            for _ in range(100):
                pi=list(range(p));pj=list(range(q));rng.shuffle(pi);rng.shuffle(pj)
                candidates.append({(pi[i],pj[k]) for i,k in S}&uncovered)
            new=max(candidates,key=len);require(bool(new),'cover progress')
            uncovered-=new;trials+=1
            for i,k in new:
                for j in range(2):covered[i,j,k]+=1
        require(trials<=cap,'logarithmic cover witness')
        require(covered==Counter({(i,j,k):1 for i in range(p) for j in range(2) for k in range(q)}),'covered full tensor')
    certificates.append(dict(pattern=D,type_counts=counts,type_edges=N,row_types=len(rows),column_types=len(cols)))

# Test product-support rigidity on explicit spaces and coordinate changes.
# A nonproduct space with r=4 has a nonsquare pivot pattern in at least one
# transformed chart in these examples. Product spaces preserve rectangular pivots.
for _ in range(100):
    U=[[Q(rng.randint(-4,4)) for _ in range(3)] for _ in range(2)]
    V=[[Q(rng.randint(-4,4)) for _ in range(3)] for _ in range(2)]
    if len(rref(U,3)[1])<2 or len(rref(V,3)[1])<2:continue
    W=[[u[i]*v[j] for i in range(3) for j in range(3)] for u in U for v in V]
    for order in [list(range(9)),[i*3+j for j in range(3) for i in range(3)]]:
        _,piv=rref([[w[k] for k in order] for w in W],9)
        require(rectangle({divmod(order[p],3) for p in piv}),'product-space pivot rectangle')
    for ell in product((-1,0,1),repeat=3):
        evaluated=[[sum(ell[i]*w[i*3+j] for i in range(3)) for j in range(3)] for w in W]
        require(len(rref(evaluated,3)[1])<=2,'product-space projection rank')
# Non-product dimension-four coordinate spaces already violate the pivot test.
for D in combinations(cells,4):
    if rectangle(D):continue
    W=[[Q(int(k==i*3+j)) for k in range(9)] for i,j in D]
    _,p=rref(W,9)
    require(not rectangle({divmod(i,3) for i in p}),'nonproduct coordinate witness')
# A rank-2 graph extension of a square pivot can hide the obstruction in
# one chart. Changing the first row exposes a nonsquare support.
W=[[Q(int(k==i*3+j)) for k in range(9)] for i,j in [(0,0),(0,1),(1,0),(1,1)]]
W[0][2*3+2]=Q(1)
_,p=rref(W,9);require(rectangle({divmod(i,3) for i in p}),'hidden example original pivot')
order=[6,7,8,0,1,2,3,4,5]
_,p=rref([[w[k] for k in order] for w in W],9)
require(not rectangle({divmod(order[i],3) for i in p}),'hidden example changed chart')

result={'status':'PASS','seed':20261203,'checks':dict(sorted(checks.items())), 'total_checks':sum(checks.values()),'coordinate_patterns_3x3':pattern_summary,'type_class_examples':certificates,
        'scope':'Finite exact identities and rational formula checks, plus floating entropy/rounding checks. Not a proof-assistant run or rank computation.'}
print(json.dumps(result,indent=2))
