#!/usr/bin/env python3
"""Exact finite checks; no third-party packages. Not a formal proof.

Tests: cycle-space parity expansion, top-degree complementation, local
correlations and positive-box telescoping, independently enumerated K4 probe
ring, all six probe specializations, exact leading degree and numerical bound,
odd-path matching projection, and the catalog's finite cubic graph instances.
"""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import json
from construction import edge, iter_host_edges, path_skeleton, build_base, verify_base


def basis(vertices, es):
    """Return GF(2) fundamental cycle masks for connected undirected graph."""
    adj = {v: [] for v in vertices}
    for j, (u, v) in enumerate(es):
        adj[u].append((v, j)); adj[v].append((u, j))
    root = vertices[0]
    path = {root: 0}
    used = set()
    q = deque([root])
    while q:
        u = q.popleft()
        for v, j in adj[u]:
            if v not in path:
                path[v] = path[u] ^ (1 << j)
                used.add(j); q.append(v)
    assert len(path) == len(vertices)
    cycles = [path[u] ^ path[v] ^ (1 << j)
              for j, (u,v) in enumerate(es) if j not in used]
    assert len(cycles) == len(es)-len(vertices)+1
    return cycles, path


def masks(cycles):
    allm = [0]
    for c in cycles:
        allm += [a ^ c for a in allm]
    return allm


def scaled_weight(mask, xs):
    # Each subset product has common denominator prod(x.denominator).
    return prod(x.numerator if mask >> j & 1 else x.denominator
                for j,x in enumerate(xs))


def parity_sums(vertices, es, xs, u=None, v=None):
    cycles, paths = basis(vertices, es)
    even = masks(cycles)
    denom = prod(x.denominator for x in xs)
    z = sum(scaled_weight(mask, xs) for mask in even)
    if u is None:
        return F(z, denom)
    path = paths[u] ^ paths[v]
    o = sum(scaled_weight(mask ^ path, xs) for mask in even)
    return F(z, denom), F(o, denom), F(o, z)


def spin_sums(vertices, es, xs, u, v):
    idx = {a:i for i,a in enumerate(vertices)}
    z = o = 0
    for ss in product((-1,1), repeat=len(vertices)):
        w = prod(x.denominator+x.numerator*ss[idx[a]]*ss[idx[b]]
                 for (a,b),x in zip(es,xs))
        z += w; o += ss[idx[u]]*ss[idx[v]]*w
    return F(z, (2**len(vertices))*prod(x.denominator for x in xs)), F(o,z)


def is_matching(mask, es, vs):
    degree = dict.fromkeys(vs, 0)
    for i,(u,v) in enumerate(es):
        if mask >> i & 1:
            degree[u] += 1; degree[v] += 1
    return all(d == 1 for d in degree.values())


def check_base_algebra(vs, es):
    m, n = len(es),len(vs)
    assert m == 3*n//2
    cycles, _ = basis(vs,es)
    em = masks(cycles)
    complement = {((1<<m)-1)^f for f in em if f.bit_count() == n}
    match = {f for f in range(1<<m) if f.bit_count() == n//2 and is_matching(f,es,vs)}
    assert complement == match
    xs = [F(1+i%4, 23) for i in range(m)]
    base = [F(2,19)]*m
    z = parity_sums(vs,es,base)
    for j,(u,v) in enumerate(es):
        zz,oo,c = parity_sums(vs,es,xs,u,v)
        zs,cs = spin_sums(vs,es,xs,u,v)
        assert zz == zs and c == cs
        subes = es[:j]+es[j+1:]; subxs = xs[:j]+xs[j+1:]
        A,B,r = parity_sums(vs,subes,subxs,u,v)
        assert zz == A+xs[j]*B
        assert c == (xs[j]+r)/(1+xs[j]*r)
        xold = xs[:j]+base[j:]
        cold = parity_sums(vs,es,xold,u,v)[2]
        z *= 1+(xs[j]-base[j])*(cold-base[j])/(1-base[j]**2)
    assert z == parity_sums(vs,es,xs)
    return len(match)


def matchings(adj, remaining):
    if not remaining:
        yield ()
        return
    u = min(remaining)
    for v in sorted(adj[u] & remaining):
        for rest in matchings(adj, remaining-{u,v}):
            yield (edge(u,v),)+rest


def check_path_projection(n):
    adj, ext, paths = path_skeleton(n)
    E = {e:k for k,e in ext.items()}
    lifts = list(matchings(adj, set(range(len(adj)))))
    images = [tuple(sorted(E[e] for e in matching if e in E)) for matching in lifts]
    assert len(set(images)) == len(images)
    assert all(len(im)==n//2 and len({u for e in im for u in e})==n for im in images)
    assert len(images) == prod(range(1,n,2))
    return len(images)


def check_ring():
    vs = list(range(4)); es = list(combinations(vs,2)); m=len(es)
    hv = [(i,v) for i in range(m) for v in vs]
    info = list(iter_host_edges(es))
    he = [(a,b) for a,b,_,_ in info]
    assert len(he)==m*m and len(set(map(lambda e: edge(*e),he)))==m*m
    degree = dict.fromkeys(hv,0)
    for a,b in he:
        degree[a]+=1;degree[b]+=1
    assert all(d==3 for d in degree.values())
    tau=F(1,11); eta=F(1,4)
    hx = [F(1+j%4, 23) for j in range(len(he)-1)]+[tau]
    all_masks, paths = basis(hv,he)
    all_masks=masks(all_masks)
    probe_idx=len(he)-1; pa,pb=he[-1]
    # Independent direct even/odd enumeration of the entire 24-vertex host.
    ze=sum(scaled_weight(mask,hx) for mask in all_masks)
    zo=sum(scaled_weight(mask^(1<<probe_idx),hx) for mask in all_masks)
    direct=F(zo,ze)
    r=[]; d=[]; local_weights=[]
    for i,(u,v) in enumerate(es):
        subes=es[:i]+es[i+1:]
        xx=[hx[j] for j,(_,_,kind,meta) in enumerate(info)
            if kind=='internal' and meta[0]==i]
        local_weights.append(xx)
        _,_,ri=parity_sums(vs,subes,xx,u,v)
        r.append(ri)
        cb,pb0=basis(vs,subes)
        d.append(min((mask^pb0[u]^pb0[v]).bit_count() for mask in masks(cb)))
    links=[hx[j] for j,(_,_,kind,_) in enumerate(info) if kind=='link']
    R=prod(links)*prod(r)
    formula=(tau+R)/(1+tau*R)
    assert formula==direct
    assert (formula-tau)/(1-tau*formula)==R
    Q=eta**(m-1)*min(F(1),(2*eta)**(3-1)/(1-2*eta))**m
    assert 0<formula-tau<=Q
    # Direct combinatorial order: shortest even subset containing the probe,
    # minus the probe; equivalent to the shortest odd subset in H-p.
    exact_order=min(mask.bit_count()-1 for mask in all_masks if mask>>probe_idx&1)
    assert exact_order==m-1+sum(d)==17
    # Specialize all blocks except i to their current constants, change the
    # weights of i, and independently recompute the whole ring at each query.
    for i,(u,v) in enumerate(es):
        hxx=hx[:]
        xx=[F(2+j%3,29) for j in range(m-1)]
        positions=[j for j,(_,_,kind,meta) in enumerate(info)
                   if kind=='internal' and meta[0]==i]
        for j,x in zip(positions,xx): hxx[j]=x
        Z=sum(scaled_weight(mask,hxx) for mask in all_masks)
        O=sum(scaled_weight(mask^(1<<probe_idx),hxx) for mask in all_masks)
        val=F(O,Z)
        kappa=prod(links)*prod(r[j] for j in range(m) if j!=i)
        recovered=(val-tau)/(1-tau*val)/kappa
        expected=parity_sums(vs,es[:i]+es[i+1:],xx,u,v)[2]
        assert recovered==expected
    return {'host_vertices':len(hv),'host_edges':len(he),
            'cycle_space_dimension':(len(he)-len(hv)+1),
            'even_subsets_enumerated':len(all_masks),
            'probe_specializations_checked':m,
            'first_nonzero_total_degree':exact_order,
            'screened_signal_decimal':float(formula-tau),
            'uniform_bound_decimal':float(Q)}


if __name__=='__main__':
    k4=list(combinations(range(4),2))
    cube=[(u,v) for u,v in combinations(range(8),2) if (u^v).bit_count()==1]
    petersen=sorted({edge(i,(i+1)%5) for i in range(5)} |
                    {edge(i,i+5) for i in range(5)} |
                    {edge(i+5,((i+2)%5)+5) for i in range(5)})
    result={'matching_complement_and_telescoping':{name:check_base_algebra(vs,es)
       for name,vs,es in [('K4',list(range(4)),k4),('cube',list(range(8)),cube),
                          ('Petersen',list(range(10)),petersen)]},
       'odd_path_projection':{str(n):check_path_projection(n) for n in (4,6)},
       'probe_ring':check_ring(),
       'large_base_instances':[verify_base(build_base(n)) for n in (32,64,128)]}
    print(json.dumps(result,indent=2))
    print('All exact finite assertions passed.')
