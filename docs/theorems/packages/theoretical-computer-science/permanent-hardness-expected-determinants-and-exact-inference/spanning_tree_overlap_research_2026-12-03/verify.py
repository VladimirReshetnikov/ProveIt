#!/usr/bin/env python3
"""Exact, dependency-free regression checks for paper.tex.
The one-query decoder uses only the oracle value, the two tree determinants,
and known gadget parameters.  The test oracle enumerates the first tree and
uses the matrix-tree theorem for the second; the exterior implementation is
independent of both the forced-gadget calculation and the matrix-tree oracle.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from functools import lru_cache
from math import comb, lcm, prod
import heapq
import json
from pathlib import Path

@lru_cache(None)
def edges(n):
    return tuple(combinations(range(n), 2))

@lru_cache(None)
def trees(n):
    eidx = {e:i for i,e in enumerate(edges(n))}
    ans = []
    for seq in product(range(n), repeat=n-2):
        deg = [1]*n
        for x in seq: deg[x] += 1
        leaves = [i for i in range(n) if deg[i] == 1]
        heapq.heapify(leaves)
        es = []
        for x in seq:
            y = heapq.heappop(leaves)
            es.append(eidx[tuple(sorted((x,y)))])
            deg[y] -= 1; deg[x] -= 1
            if deg[x] == 1: heapq.heappush(leaves,x)
        es.append(eidx[tuple(sorted(leaves))])
        ans.append(tuple(sorted(es)))
    assert len(ans) == n**(n-2) and len(set(ans)) == len(ans)
    return tuple(ans)


def det(a):
    """Fraction-free Bareiss with exact integer divisions."""
    a = [row[:] for row in a]; n = len(a); prev = 1; sign = 1
    if not n: return 1
    for k in range(n-1):
        if a[k][k] == 0:
            i = next((i for i in range(k+1,n) if a[i][k]), None)
            if i is None: return 0
            a[k],a[i] = a[i],a[k]; sign = -sign
        piv = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                u = a[i][j]*piv - a[i][k]*a[k][j]
                a[i][j],rem = divmod(u,prev)
                assert rem == 0
        for i in range(k+1,n): a[i][k] = 0
        prev = piv
    return sign*a[-1][-1]


def tree_sum_int(n,w):
    a = [[0]*(n-1) for _ in range(n-1)]
    for (i,j),x in zip(edges(n),w):
        if i<n-1: a[i][i] += x
        if j<n-1: a[j][j] += x
        if j<n-1: a[i][j] -= x; a[j][i] -= x
    return det(a)


def integral_weights(w):
    w = tuple(map(Q,w)); d = lcm(*(x.denominator for x in w))
    return tuple(int(x*d) for x in w), d


def tree_sum(n,w):
    a,d = integral_weights(w)
    return Q(tree_sum_int(n,a),d**(n-1))


def oracle_F(n,w,v,lam):
    """Exact numerator, computed by first-tree enumeration + determinant."""
    a,da = integral_weights(w); b,db = integral_weights(v)
    lam = Q(lam); p,q = lam.numerator,lam.denominator
    out = 0
    for T in trees(n):
        wt = prod(a[e] for e in T)
        if not wt: continue
        tset = set(T)
        out += wt*tree_sum_int(n,tuple(x*(p if e in tset else q)
                                        for e,x in enumerate(b)))
    return Q(out,(da*db*q)**(n-1))


def oracle_coeff(n,w,v,j):
    """Independent exact pair enumeration (small n only)."""
    a,da = integral_weights(w); b,db = integral_weights(v)
    first = [(sum(1<<e for e in T),prod(a[e] for e in T)) for T in trees(n)]
    second = [(sum(1<<e for e in T),prod(b[e] for e in T)) for T in trees(n)]
    val = sum(x*y for s,x in first for t,y in second
              if x and y and (s&t).bit_count()==j)
    return Q(val,(da*db)**(n-1))


def per(x):
    m = len(x)
    return sum(prod(x[i][p[i]] for i in range(m)) for p in permutations(range(m)))


def gadget(X,z,j=0):
    m = len(X); n = 2*m+2+j
    a,b = 0,1; L = list(range(2,2+m)); R = list(range(2+m,2+2*m))
    h = list(range(2+2*m,n)); idx = {e:i for i,e in enumerate(edges(n))}
    w = [0]*len(idx); v = [0]*len(idx); f = set(); g = set()
    def set_edge(vec,i,l,val,forced=None):
        p = idx[tuple(sorted((i,l)))]; vec[p] = val
        if forced is not None: forced.add(p)
    set_edge(w,a,b,z,f)
    for rt in R: set_edge(w,a,rt,z,f); set_edge(v,b,rt,-m)
    for li in L: set_edge(v,b,li,z,g)
    set_edge(v,a,L[0],z,g)
    for i,li in enumerate(L):
        for t,rt in enumerate(R):
            set_edge(w,li,rt,X[i][t]); set_edge(v,li,rt,1)
    for hs in h: set_edge(w,a,hs,z,f); set_edge(v,a,hs,z,g)
    assert len(f)==len(g)==m+1+j
    return n,w,v,f,g


def forced_identity(X,lam,j=0):
    """Top coefficient checked by enumerating actual trees, not row maps."""
    n,w,v,f,g = gadget(X,1,j)
    first=[(set(T),prod(w[e] for e in T)) for T in trees(n) if f.issubset(T)]
    second=[(set(U),prod(v[e] for e in U)) for U in trees(n) if g.issubset(U)]
    return sum(x*y*Q(lam)**len(T&U) for T,x in first for U,y in second if x and y)


def digit_parameters(m,j,lam=None):
    n = 2*m+2+j; D = 2*(n-1); k = 2*(m+1+j)
    if lam is None: Q0=C0=1
    else:
        lam=Q(lam); Q0=lam.denominator**(n-1)
        C0=max(1,lam.numerator,lam.denominator)**(n-1)
    M=n**(2*(n-2))*C0*(m+3)**D
    B=1 << max(2*M+1,(m+2)*(1<<(n*n))).bit_length()
    return n,D,k,Q0,M,B


def encode(X,j=0,lam=None):
    m=len(X); n,D,k,Q0,M,B=digit_parameters(m,j,lam)
    _,w,v,_,_=gadget(X,Q(1,B**(D+1)),j)
    w=[1+Q(x-1,B) for x in w]; v=[1+Q(x-1,B) for x in v]
    assert all(1-Q(1,1<<(n*n))<=x<=1 for x in w+v)
    return n,w,v


def decode(value,n,w,v,m,j=0,lam=None):
    """Given one exact probability query, recover the permanent."""
    N,D,k,Q0,M,B=digit_parameters(m,j,lam); assert N==n
    J=D+(D+1)*k
    I=value*tree_sum(n,w)*tree_sum(n,v)*Q0*B**J
    assert I.denominator==1
    I=int(I); coeff={}
    for e in range(J,-1,-1):
        a=I%B
        if a>B//2: a-=B
        assert abs(a)<=M
        I=(I-a)//B; coeff[e]=a
    assert I==0
    top=sum(coeff[(D+1)*k+i] for i in range(D+1))
    gamma=(-1)**m if lam is None else (Q(lam)-1)**m
    out=Q(top)/(Q0*gamma)
    assert out.denominator==1
    return int(out)


def uniform_recurrence(n,lam):
    a=[Q(1)]; h=(Q(lam)-1)/(n*n)
    for l in range(1,n+1):
        a.append(sum(comb(l-1,s-1)*s**s*h**(s-1)*a[l-s] for s in range(1,l+1)))
    return a[n]


def wedge_sign(mask,i):
    """Right-multiply ordered basis wedge by e_i."""
    return -1 if (mask>>(i+1)).bit_count()%2 else 1


def exterior(n,w,v,lam):
    r=n-1; state={(0,0,0,0):Q(1)}
    for (i,j),a,b in zip(edges(n),w,v):
        vec=[(i,1)]+([(j,-1)] if j<r else [])
        opts=[((None,)*4,Q(1))]
        for (u,s),(t,h) in product(vec,repeat=2):
            opts.append(((u,t,None,None),Q(a*s*h)))
            opts.append(((None,None,u,t),Q(b*s*h)))
            for (v1,s1),(v2,s2) in product(vec,repeat=2):
                opts.append(((u,t,v1,v2),Q(lam*a*b*s*h*s1*s2)))
        new={}
        for masks,co in state.items():
            for indices,d in opts:
                if not d: continue
                msk=list(masks); sgn=1
                for f,x in enumerate(indices):
                    if x is None: continue
                    if msk[f]>>x&1: break
                    sgn*=wedge_sign(msk[f],x); msk[f]|=1<<x
                else:
                    key=tuple(msk); new[key]=new.get(key,0)+co*d*sgn
        state={k:x for k,x in new.items() if x}
    return state.get(((1<<r)-1,)*4,0)


def main():
    result={"status":"passed", "forced_identity":[], "one_query":[],
            "uniform_recurrence":[], "exterior":[]}
    mats=[[[2]],[[-3]],[[1,2],[3,4]],[[1,-2],[0,3]]]
    for X in mats:
        for lam in [0,1,2,Q(3,2),-1]:
            for j in ([0,1] if len(X)==1 else [0]):
                obs=forced_identity(X,lam,j)
                expected=Q(lam)**j*(Q(lam)-1)**len(X)*per(X)
                assert obs==expected,(X,lam,j,obs,expected)
                result['forced_identity'].append(dict(m=len(X),j=j,lambda_=str(lam),value=str(obs)))
    # The coefficient identity can be tested directly on actual forced tree pairs.
    for j in (0,1,2):
        X=[[2]]; n,w,v,f,g=gadget(X,1,j)
        direct=sum(prod(w[e] for e in T)*prod(v[e] for e in U)
                   for T in trees(n) if f.issubset(T)
                   for U in trees(n) if g.issubset(U) and len(set(T)&set(U))==j)
        assert direct==-2
        result['forced_identity'].append(dict(m=1,j=j,coefficient=direct))
    for X,j,lam in [([[0]],0,Q(0)),([[1]],0,Q(2)),([[1]],0,Q(3,2)),
                    ([[1]],1,None),([[1,1],[1,1]],0,Q(0)),
                    ([[1,0],[1,1]],0,Q(2))]:
        m=len(X); n,w,v=encode(X,j,lam)
        # second vector is independent of X
        assert v==encode([[0]*m for _ in range(m)],j,lam)[2]
        F=oracle_coeff(n,w,v,j) if lam is None else oracle_F(n,w,v,lam)
        H=F/(tree_sum(n,w)*tree_sum(n,v))
        found=decode(H,n,w,v,m,j,lam)
        assert found==per(X)
        result['one_query'].append(dict(m=m,N=n,j=j,lambda_=str(lam),
                                        permanent=found,base_bits=digit_parameters(m,j,lam)[-1].bit_length(),
                                        answer_bits=H.numerator.bit_length()+H.denominator.bit_length()))
    for n in range(2,7):
        w=[1]*len(edges(n))
        for lam in [0,1,2,Q(3,2)]:
            exact=oracle_F(n,w,w,lam)/tree_sum(n,w)**2
            rec=uniform_recurrence(n,lam)
            assert rec==exact
            result['uniform_recurrence'].append(dict(N=n,lambda_=str(lam),value=str(rec)))
    for n in (3,4):
        w=[Q(i+2,3) for i in range(len(edges(n)))]
        v=[Q(i+3,5) for i in reversed(range(len(edges(n))))]
        for lam in (0,Q(3,2),2):
            ext=exterior(n,w,v,Q(lam)); exact=oracle_F(n,w,v,lam)
            assert ext==exact
            result['exterior'].append(dict(N=n,lambda_=str(lam),value=str(ext)))
    result['counts']={k:len(v) for k,v in result.items() if isinstance(v,list)}
    Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result['counts'],indent=2)); print('All exact checks passed.')

if __name__=='__main__': main()
