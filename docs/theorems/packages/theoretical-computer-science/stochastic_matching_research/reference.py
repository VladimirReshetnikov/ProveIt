"""Exact reference routines for the stochastic-matching paper.

Only standard-library dependencies. The local algorithm implements Eq. (A_k).
The exhaustive backend is intentionally small-instance only.
All public matrices of failure probabilities use q=1-p.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def subsets(seq, maxsize=None):
    seq = tuple(seq)
    if maxsize is None:
        maxsize = len(seq)
    for j in range(min(len(seq), maxsize)+1):
        yield from combinations(seq, j)


def neighbors(n, mask):
    """Vertex IDs 0..n-1 left, n..2n-1 right; neighbor masks local to side."""
    out = [0]*(2*n)
    for i in range(n):
        for j in range(n):
            if mask >> (i*n+j) & 1:
                out[i] |= 1 << j
                out[n+j] |= 1 << i
    return out


def deficiency(n, mask):
    """Independent exact augmenting-path algorithm, not Hall enumeration."""
    adj = neighbors(n, mask)[:n]
    mate = [-1]*n
    def visit(i, seen):
        for j in range(n):
            if adj[i] >> j & 1 and j not in seen:
                seen.add(j)
                if mate[j] == -1 or visit(mate[j], seen):
                    mate[j] = i
                    return True
        return False
    return n-sum(visit(i, set()) for i in range(n))


def local_def(n, U, N):
    """Equation (local); N supports indexing on vertices in U."""
    best = 0
    for side in (tuple(v for v in U if v<n), tuple(v for v in U if v>=n)):
        for W in subsets(side):
            u = 0
            for v in W:
                u |= N[v]
            best = max(best, len(W)-u.bit_count())
    return best


def mobius(n, U, N, h):
    return sum((-1)**(len(U)-len(V))*h(local_def(n,V,N)) for V in subsets(U))


def truncated_graph(n, mask, k, h=lambda d:d):
    N = neighbors(n,mask)
    B = [v for v in range(2*n) if N[v].bit_count()<k]
    return sum(mobius(n,U,N,h) for U in subsets(B,k))


def local_approximation(q, k, h=lambda d:d):
    """Exact arithmetic evaluation of A_{k,h}, no exhaustive graph sum."""
    n = len(q)
    if not (k>=1 and len(q)>0 and all(len(row)==n for row in q)):
        raise ValueError('square nonempty matrix and k>=1 required')
    q = [[F(x) for x in row] for row in q]
    lists = [sum(1<<i for i in V) for V in subsets(range(n),k-1)]
    answer = F(0)
    for U in subsets(range(2*n),k):
        if not U:
            answer += h(0)
            continue
        # Edges incident to selected vertices; list each once.
        UL = {v for v in U if v<n}
        UR = {v-n for v in U if v>=n}
        incidence = [(i,j) for i in range(n) for j in range(n) if i in UL or j in UR]
        for pattern in product(lists,repeat=len(U)):
            N = dict(zip(U,pattern))
            if any(((N[i]>>j)&1)!=((N[n+j]>>i)&1) for i in UL for j in UR):
                continue
            weight=F(1)
            for i,j in incidence:
                present = (N[i]>>j)&1 if i in UL else (N[n+j]>>i)&1
                weight *= 1-q[i][j] if present else q[i][j]
                if weight==0:
                    break
            if weight:
                answer += weight*mobius(n,U,N,h)
    return answer


def exact_observable(q, h=lambda d:d):
    """Exhaustive independent reference using a common integer denominator."""
    n = len(q)
    q = [F(x) for row in q for x in row]
    forced=0
    var=[]
    for e,x in enumerate(q):
        if x==0:
            forced |= 1<<e
        elif x!=1:
            var.append((e,x.numerator,x.denominator-x.numerator,x.denominator))
    den=prod(d for _,_,_,d in var)
    total=0
    for status in product((0,1),repeat=len(var)):
        mask=forced
        w=1
        for present,(e,a,b,_) in zip(status,var):
            if present:
                mask |= 1<<e
                w *= b
            else:
                w *= a
        total += w*h(deficiency(n,mask))
    return F(total)/den


def error_parameters(n,k):
    C=max(k*(k+1),(k+1)*(k-1)+(k+1)**2//4)
    m=(k+1)*n-C
    W=8*n**(2*k+1)+(1+(k+1)*(4*n)**k)*(2*n)**(k+1)*n**(k*(k+1))
    return m,W


def first_order(q):
    n=len(q)
    return sum(prod(F(x) for x in row) for row in q)+sum(prod(F(q[i][j]) for i in range(n)) for j in range(n))


def survival_to_failure(p):
    return [[1-F(x) for x in row] for row in p]


def padded(p, universal):
    m=len(p)
    return [list(row)+[F(0)] for row in p]+[[F(int(universal))]*m+[F(0)]]


def interpolate_coeff(xs, ys, degree):
    """Lagrange coefficient extraction, exact rational arithmetic."""
    ans=F(0)
    for i,xi in enumerate(xs):
        coeff=[F(1)]
        den=F(1)
        for j,xj in enumerate(xs):
            if j==i: continue
            new=[F(0)]*(len(coeff)+1)
            for k,c in enumerate(coeff):
                new[k] -= c*xj
                new[k+1] += c
            coeff=new
            den *= xi-xj
        ans += ys[i]*coeff[degree]/den
    return ans


def interpolate_value(xs,ys,x):
    return sum(y*prod((x-xj)/(xi-xj) for j,xj in enumerate(xs) if i!=j)
               for i,(xi,y) in enumerate(zip(xs,ys)))


def exact_def_survival(p):
    return exact_observable(survival_to_failure(p))


def box_def_survival(p):
    """Reduce boundary query to rational queries strictly in (2/3,3/4)."""
    n=len(p)
    c=F(17,24)
    xs=[F(i+1,100*(n*n+1)) for i in range(n*n+1)]
    ys=[]
    for t in xs:
        query=[[c+t*(F(x)-c) for x in row] for row in p]
        assert all(F(2,3)<x<F(3,4) for row in query for x in row)
        ys.append(exact_def_survival(query))
    return interpolate_value(xs,ys,F(1))


def permanent_via_deficiency(X, oracle=exact_def_survival):
    m=len(X)
    xs=[F(i,m*m) for i in range(m*m+1)]
    ys=[]
    for t in xs:
        p=[[t*F(x) for x in row] for row in X]
        ys.append(1-oracle(padded(p,False))+oracle(padded(p,True)))
    return interpolate_coeff(xs,ys,m)
