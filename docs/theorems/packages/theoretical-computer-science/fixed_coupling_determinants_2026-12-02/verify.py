#!/usr/bin/env python3
"""Exact finite checks of the path identity, reduction and precision claims.
No third-party dependencies. This is not a proof of the asymptotic claims.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
import random
from pathlib import Path


def path_values(L, q):
    t = F(1, q*q)
    P = [F(1), F(1)]
    for i in range(2, L+1):
        P.append(P[-1] + t*P[-2])
    return P


def constants(v, edges, L, q):
    P = path_values(L, q)
    A = P[L-1]
    R = A + 3*F(1, q*q)*P[L-2]
    J = q**(L-1)*R
    assert J.denominator == 1
    B = q*q*int(J)**2
    C = A**(2*v-len(edges))*R**v
    assert B >= q**(2*L)
    return B, C


def subdivision(v, edges, L):
    n = v
    out = []
    marked = []
    deg = [0]*v
    for u,w in edges:
        deg[u] += 1
        deg[w] += 1
        p = [u] + list(range(n, n+L-1)) + [w]
        n += L-1
        marked.append(len(out))
        out.extend(zip(p, p[1:]))
    for u,d in enumerate(deg):
        assert d <= 3
        for _ in range(3-d):
            p = [u] + list(range(n, n+L-1))
            n += L-1
            out.extend(zip(p,p[1:]))
    assert n == v + (3*v-len(edges))*(L-1)
    return n, out, marked


def profile(v, edges):
    # Independent direct subset enumeration, only used on small base graphs.
    a = [0]*(v//2+1)
    masks = [(1<<u)|(1<<w) for u,w in edges]
    for S in range(1<<len(edges)):
        used = k = 0
        for i,m in enumerate(masks):
            if S>>i&1:
                if used & m:
                    break
                used |= m
                k += 1
        else:
            a[k] += 1
    return a


def weighted_rec(v, edges, q):
    # Independent exact vertex deletion recurrence for q^v Z_G(q^-2).
    # The monomer contributes q; an occupied edge contributes 1.
    adj = [0]*v
    for u,w in edges:
        adj[u] |= 1<<w
        adj[w] |= 1<<u
    @lru_cache(None)
    def rec(mask):
        if not mask:
            return 1
        vertices = [i for i in range(v) if mask>>i&1]
        u = min(vertices, key=lambda i:(adj[i]&mask).bit_count())
        rest = mask ^ (1<<u)
        result = q*rec(rest)
        neighbors = adj[u]&rest
        while neighbors:
            bit = neighbors & -neighbors
            neighbors ^= bit
            result += rec(rest^bit)
        return result
    return F(rec((1<<v)-1), q**v)


def pm(v, edges, weights=None):
    # Independent weighted perfect-matching recursion.
    adj = [[] for _ in range(v)]
    if weights is None:
        weights = [1]*len(edges)
    for (u,w),x in zip(edges,weights):
        adj[u].append((w,x))
        adj[w].append((u,x))
    @lru_cache(None)
    def rec(mask):
        if not mask:
            return 1
        vertices = [i for i in range(v) if mask>>i&1]
        u = min(vertices, key=lambda i:sum(mask>>j&1 for j,_ in adj[i]))
        rest = mask ^ (1<<u)
        return sum(x*rec(rest^(1<<w)) for w,x in adj[u] if rest>>w&1)
    return rec((1<<v)-1)


def direct_coins(v, edges, q, p=None):
    # Direct enumeration of determinant of each diagonal sample.
    if p is None:
        p = [F(1)]*len(edges)
    total = F(0)
    for signs in product((-1,1),repeat=len(edges)):
        d = [F(1)]*v
        for (u,w),s,x in zip(edges,signs,p):
            d[u] += s*x/q
            d[w] += F(s,q)
        assert all(1-F(3,q)<=a<=1+F(3,q) for a in d)
        val = F(1)
        for a in d:
            val *= a
        total += val
    return total / 2**len(edges)


def matching_weighted_direct(v, edges, weights):
    ans = F(0)
    for flags in product((0,1),repeat=len(edges)):
        covered = set()
        val = F(1)
        for flag,(u,w),x in zip(flags,edges,weights):
            if flag:
                if u in covered or w in covered:
                    break
                covered.update((u,w))
                val *= x
        else:
            ans += val
    return ans


def split_degree(v, edges):
    incidence = [[] for _ in range(v)]
    for i,(u,w) in enumerate(edges):
        incidence[u].append(i)
        incidence[w].append(i)
    assert all(incidence)
    ports = {}
    n = 0
    out = []
    for u,inc in enumerate(incidence):
        d = len(inc)
        for j,e in enumerate(inc):
            ports[u,e] = n+2*j
        out.extend((n+j,n+j+1) for j in range(2*d-2))
        n += 2*d-1
    out.extend((ports[u,i],ports[w,i]) for i,(u,w) in enumerate(edges))
    assert n == 4*len(edges)-v
    return n,out


def nearest_int(x):
    return (2*x.numerator + x.denominator)//(2*x.denominator)


def digits(T,B,r):
    a = [0]*(r+1)
    for j in range(r,-1,-1):
        T,a[j] = divmod(T,B)
    assert T == 0
    return a


def check_one(v,edges,L,q):
    n, g, marked = subdivision(v,edges,L)
    a = profile(v,edges)
    B,C = constants(v,edges,L,q)
    z = sum(F(x,B**j) for j,x in enumerate(a))
    expected = C*z
    observed = weighted_rec(n,g,q)
    assert observed == expected, (v,edges,L,q)
    h = len(a)-1
    T = B**h*observed/C
    assert T.denominator == 1
    assert digits(int(T),B,h)==a
    assert (observed-C)/observed <= F(len(edges),B)
    # Check both extremal signs of allowed relative noise.
    prefix_checks = 0
    for r in range(h+1):
        trunc = C*sum(F(x,B**j) for j,x in enumerate(a[:r+1]))
        assert (observed-trunc)/observed <= F(2**len(edges),B**r*(B-1))
        for s in (-1,1):
            approx = observed*(1+F(s,8*B**r))
            result = nearest_int(B**r*approx/C)
            assert digits(result,B,r)==a[:r+1]
            prefix_checks += 1
    if v%2==0:
        xs = [F(j+2,j+3) for j in range(len(edges))]
        w = [F(1)]*len(g)
        for j,x in zip(marked,xs):
            w[j] = x
        assert pm(n,g,w)==pm(v,edges,xs)
    return n,prefix_checks


def main():
    rng = random.Random(20261202)
    result = {'status':'PASS','seed':20261202,'cassini_checks':0,
              'direct_coin_checks':0,'path_identity_checks':0,
              'prefix_decoding_checks':0,'weighted_pm_specializations':0,
              'degree_split_checks':0,'max_expanded_vertices':0}
    for q in (12,17,29):
        t=F(1,q*q)
        P=path_values(31,q)
        for j in range(2,32):
            assert P[j]*P[j-2]-P[j-1]**2==(-1)**j*t**(j-1)
            result['cassini_checks']+=1
    # Exhaust all labeled four-vertex graphs, including non-bipartite inputs:
    # the renormalization formula itself does not need bipartiteness.
    for bits in product((0,1),repeat=6):
        es=[e for e,b in zip(combinations(range(4),2),bits) if b]
        for q in (12,17):
            p=[F(i+1,i+2) for i in range(len(es))]
            assert direct_coins(4,es,q,p)==matching_weighted_direct(4,es,[x/q**2 for x in p])
            result['direct_coin_checks']+=1
        n,c=check_one(4,es,3,12)
        result['path_identity_checks']+=1
        result['prefix_decoding_checks']+=c
        result['weighted_pm_specializations']+=1
        result['max_expanded_vertices']=max(n,result['max_expanded_vertices'])
    # Larger L and base graphs. Choose L>=v so the radix condition is automatic.
    for v in (1,2,3,4,5,6):
        for L in (7,9):
            es=[]; ds=[0]*v
            all_es=list(combinations(range(v),2)); rng.shuffle(all_es)
            for u,w in all_es:
                if ds[u]<3 and ds[w]<3 and rng.random()<0.6:
                    es.append((u,w)); ds[u]+=1; ds[w]+=1
            n,c=check_one(v,es,L,29)
            result['path_identity_checks']+=1
            result['prefix_decoding_checks']+=c
            result['weighted_pm_specializations']+=int(v%2==0)
            result['max_expanded_vertices']=max(n,result['max_expanded_vertices'])
    # All 3x3 binary permanents with no isolated vertex, and a dense 4x4.
    for m in (3,4):
        patterns=product((0,1),repeat=m*m) if m==3 else [tuple([1]*(m*m))]
        for pat in patterns:
            es=[(i,m+j) for i in range(m) for j in range(m) if pat[i*m+j]]
            if len(set(u for u,w in es))<m or len(set(w for u,w in es))<m:
                continue
            n,split=split_degree(2*m,es)
            assert pm(n,split)==pm(2*m,es)
            result['degree_split_checks']+=1
    # Explicit small example: H=one edge, v=2, L=3, q=12.
    B,C=constants(2,[(0,1)],3,12)
    assert B==12**2*(12**2+4)**2
    result['example']={'base_graph':'K2','q':12,'L':3,'B':B,'C':str(C),
                       'relative_error_using_C':str(F(1,B+1))}
    target=Path(__file__).with_name('verification.json')
    target.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
