#!/usr/bin/env python3
"""Exact finite checks and canonical permutation generator (Python standard library).

Does not compute asymptotic tensor ranks or run the upstream PCP reduction.
The reported defect interval uses the accepted triangle-expansion theorem.
"""
from __future__ import annotations
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import random

D = 17
K = 1600 * 4 * 16100 * 187
ROOT = Path(__file__).resolve().parent


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def simple_edges(n, edges):
    result = [edge(a,b) for a,b in edges]
    if any(not 0 <= a < b < n for a,b in result) or len(set(result)) != len(result):
        raise ValueError('expected a simple graph on vertices 0,...,n-1')
    return sorted(result)


def degrees(edges):
    return Counter(v for e in edges for v in e)


def maxdegree(edges):
    return max(degrees(edges).values(), default=0)


def deficit(edges, colors):
    return sum(colors[a] == colors[b] for a,b in edges)


def exact_deficit(n, edges):
    return min(deficit(edges, c) for c in product(range(3), repeat=n))


def equality_edges(a,b,u,w):
    return [edge(a,u),edge(a,w),edge(b,u),edge(b,w),edge(u,w)]


def expand(base, new_vertices):
    assert len(base) == len(new_vertices)
    ans = []
    for (a,b), z in zip(base,new_vertices):
        ans += [edge(a,b),edge(a,z),edge(b,z)]
    return sorted(ans)


def relabel(edges, pi):
    return sorted(edge(pi[a], pi[b]) for a,b in edges)


def parameters(n,d=D):
    m = d*n//2
    return m, 5*d*n+m, 8*d*n+3*m


def template(n,d=D):
    """Return labelled halves in the same 0..L-1 coordinates, not global IDs."""
    M,Q,L = parameters(n,d)
    A = sorted(edge(3*i+a,3*i+b) for i in range(M) for a,b in combinations(range(3),2))
    B0 = []
    for v in range(n):
        for j in range(d):
            a,b = v*d+j, v*d+(j+1)%d
            u,w = n*d+2*(v*d+j), n*d+2*(v*d+j)+1
            B0 += equality_edges(a,b,u,w)
    B0.sort()
    B = expand(B0, list(range(3*d*n,8*d*n)))
    return A,B,B0,M,Q,L


def construct(n, edges, d=D):
    """Build P, the half-swap involution pi, and the single-copy overlay H."""
    edges = simple_edges(n,edges)
    if n < 1 or maxdegree(edges) > d or d < 3:
        raise ValueError('n must be positive; graph degree must be <= port count >=3')
    A,B,B0,M,Q,L = template(n,d)
    m = len(edges)
    used_ports = Counter()
    matching = []
    for v,w in edges:
        a,b = v*d+used_ports[v], w*d+used_ports[w]
        used_ports[v] += 1
        used_ports[w] += 1
        matching.append(edge(a,b))
    reserve = iter(range(8*d*n,L))
    for _ in range(M-m):
        matching.append(edge(next(reserve),next(reserve)))
    private = [next(reserve) for _ in range(M)]
    f = []
    for (a,b),z in zip(matching,private):
        f.extend([a,b,z])
    assert len(set(f)) == len(f) == 3*M
    assigned = set(f)
    f += [i for i in range(L) if i not in assigned]
    assert sorted(f)==list(range(L))
    inv = [0]*L
    for x,y in enumerate(f):
        inv[y] = x
    pi = [L+y for y in f] + inv
    P = A+[(a+L,b+L) for a,b in B]
    H = sorted(B+relabel(A,f))
    J = sorted(B0+matching)
    # Independent invariants for the claimed reduction.
    assert len(pi) == 2*L and all(pi[pi[i]]==i and pi[i]!=i for i in range(2*L))
    assert len(P)==len(set(P))==3*Q and len(J)==len(set(J))==Q
    assert len(H)==len(set(H))==3*Q
    assert maxdegree(P)<=8 and maxdegree(J)<=5 and maxdegree(H)<=10
    assert len(set(v for e in matching for v in e))==2*M
    expected = sorted(B+expand(matching,private))
    assert H==expected
    overlay = sorted(P+relabel(P,pi))
    assert len(overlay)==len(set(overlay))==6*Q
    expected_overlay = sorted(relabel(H,inv)+[(a+L,b+L) for a,b in H])
    assert overlay==expected_overlay
    # Cut separating all expansion-private vertices achieves 2Q per H.
    cut = set(range(3*d*n,8*d*n))|set(private)
    assert sum((a in cut) != (b in cut) for a,b in H)==2*Q
    # Explicit 3-coloring of the template; all triangles have 3 colors.
    colors = [0]*L
    for i in range(n*d):
        colors[n*d+2*i] = 1
        colors[n*d+2*i+1] = 2
    for (a,b),z in zip(B0,range(3*d*n,8*d*n)):
        assert colors[a]!=colors[b]
        colors[z] = 3-colors[a]-colors[b]
    assert deficit(B,colors)==0
    assert deficit(A,[i%3 for i in range(L)])==0
    return dict(n=n,d=d,M=M,Q=Q,L=L,k=2*L,input_edges=edges,
                left_edges=A,right_edges=B,template_edges=sorted(P),
                left_to_right=f,permutation=pi,base_edges=J,
                single_overlay_edges=H,actual_matching=matching[:m],
                matching_edges=matching,private_matching_vertices=private,
                product_edges=overlay)


def gadget_test():
    tested=0
    es=equality_edges(0,1,2,3)
    for a,b in product(range(3),repeat=2):
        vals=[deficit(es,(a,b,u,w)) for u,w in product(range(3),repeat=2)]
        assert min(vals)==int(a!=b)
        tested+=len(vals)
    return tested


def cycle_dp(d=D):
    """Enumerate feasible (color counts, transition count) states, exactly.
    Symmetry lets us fix the first color to zero without losing any bound.
    """
    states={(0,1,0,0,0)}  # last, count0, count1, count2, internal breaks
    for _ in range(1,d):
        states={(c,n0+(c==0),n1+(c==1),n2+(c==2),b+(last!=c))
                for last,n0,n1,n2,b in states for c in range(3)}
    best=Fraction(0); tested=0
    for last,n0,n1,n2,b in states:
        b+=int(last!=0)
        r=d-max(n0,n1,n2)
        assert r<=4*b and b!=1
        if b:
            best=max(best,Fraction(r,b))
        tested+=1
    assert best==4
    return tested,best


def compressed_objective(n,d,port_colors,actual_matching):
    """Minimize all private and dummy colors using the exact gadget identity."""
    unequal=sum(port_colors[v*d+j]!=port_colors[v*d+(j+1)%d]
                for v in range(n) for j in range(d))
    mono=deficit(actual_matching,port_colors)
    return mono+unequal,mono,unequal


def check_rounding(record, colors):
    n,d=record['n'],record['d']
    val,U,B=compressed_objective(n,d,colors,record['actual_matching'])
    plur=[]; r=0
    for v in range(n):
        cv=colors[v*d:(v+1)*d]
        cnt=Counter(cv)
        c=min(range(3),key=lambda c:(-cnt[c],c))
        plur.append(c); r+=d-cnt[c]
    rounded=deficit(record['input_edges'],plur)
    # Bound used in paper (for d=17, also valid for d=3 toy instances).
    assert r<=4*B and rounded<=U+r<=4*val
    return val


def small_exhaustive():
    tests=0; instances=0
    n,d=3,3
    possible=list(combinations(range(n),2))
    for mask in range(1<<len(possible)):
        edges=[e for i,e in enumerate(possible) if mask>>i&1]
        rec=construct(n,edges,d)
        delta=exact_deficit(n,edges)
        val=min(check_rounding(rec,c) for c in product(range(3),repeat=n*d))
        tests+=3**(n*d); instances+=1
        assert Fraction(delta,4)<=val<=delta
    # Non-3-colorable four-vertex toy graph. Exact compressed enumeration.
    n=4; edges=list(combinations(range(n),2))
    rec=construct(n,edges,d)
    val=min(check_rounding(rec,c) for c in product(range(3),repeat=n*d))
    assert val==1 and exact_deficit(n,edges)==1
    tests+=3**(n*d); instances+=1
    return instances,tests


def make_example(record):
    n=record['n']; Q=record['Q']
    result={**record,'field_independent_conditional_claims':{
        'log2_individual_asymptotic_rank':str(Fraction(9*Q,4)),
        'log2_individual_max_flattening_rank':2*Q,
        'log2_product_max_flattening_rank':4*Q,
        'local_ambient_dimension':256,
        'max_product_effective_local_dimension':1024}}
    if n<=10:
        delta=exact_deficit(n,record['input_edges'])
        result['exact_input_coloring_deficit']=delta
        result['field_independent_conditional_claims']['log2_multiplicativity_defect_interval']=[str(Fraction(delta,3200)),str(Fraction(3*delta,2))]
    result['indexing']='All vertices and permutation images are zero-based. Half-local edge lists use 0..L-1; full template and product use 0..2L-1.'
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',type=Path,help='JSON {"n":..., "edges":[[u,v],...]}')
    ap.add_argument('--output',type=Path,help='write generated reduction to this JSON path')
    ap.add_argument('--quick',action='store_true',help='skip exhaustive small-port checks')
    args=ap.parse_args()
    if args.input:
        dat=json.loads(args.input.read_text())
        result=make_example(construct(dat['n'],dat['edges']))
        payload=json.dumps(result,indent=2)+'\n'
        if args.output: args.output.write_text(payload)
        else: print(payload,end='')
        return
    print('Exact checks of permutation-induced graph tensor reduction')
    print('Equality gadget colorings checked:',gadget_test())
    states,best=cycle_dp()
    print('Feasible 17-cycle DP terminal states:',states,'; sharp ratio:',best)
    assert K==19_268_480_000 and Fraction(1,40_000_000_000)<Fraction(1,2*K)
    for n in range(1,1001):
        M,Q,L=parameters(n)
        assert Q>=85*n and 2*L<=323*n
        # On inputs with no isolated vertices, m >= ceil(n/2).
        assert Q<=187*((n+1)//2)
    print('Gap constant and 1,000 size bounds checked:',K)
    rng=random.Random(20261203)
    rounds=0; instances=0
    for n in list(range(1,12))+[17,18,25,40]:
        all_edges=list(combinations(range(n),2))
        for rep in range(4):
            rng.shuffle(all_edges)
            deg=Counter(); edges=[]
            for a,b in all_edges:
                if rng.random()<0.65 and deg[a]<D and deg[b]<D:
                    edges.append((a,b));deg[a]+=1;deg[b]+=1
            rec=construct(n,edges);instances+=1
            for _ in range(20):
                colors=[rng.randrange(3) for _ in range(n*D)]
                check_rounding(rec,colors);rounds+=1
            # Extension of arbitrary original colorings has precisely original cost.
            colors=[rng.randrange(3) for _ in range(n)]
            ports=[c for c in colors for _ in range(D)]
            val,_,_=compressed_objective(n,D,ports,rec['actual_matching'])
            assert val==deficit(edges,colors)
    print('Full-size wiring, degree, overlay, cut and extension instances:',instances)
    print('Random full-size port-color rounding checks:',rounds)
    if not args.quick:
        count,tests=small_exhaustive()
        print('Exhaustive 3-port toy instances:',count,'; port assignments:',tests)
    example_dir=ROOT/'examples';example_dir.mkdir(exist_ok=True)
    for name,edges in [('C4',[(0,1),(1,2),(2,3),(0,3)]),('K4',list(combinations(range(4),2)))]:
        record=construct(4,edges)
        result=make_example(record)
        path=example_dir/(name.lower()+'_reduction.json')
        path.write_text(json.dumps(result,separators=(',',':'))+'\n')
        print(name, 'k=',result['k'],'Q=',result['Q'],'delta=',result['exact_input_coloring_deficit'],
              'conditional defect interval=',result['field_independent_conditional_claims']['log2_multiplicativity_defect_interval'])
    print('All checks passed. No asymptotic ranks were numerically computed.')

if __name__=='__main__':
    main()
