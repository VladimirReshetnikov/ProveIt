#!/usr/bin/env python3
"""Finite reproducibility checks (stdlib only). Not a formal proof."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from math import sqrt, log, log2, ceil, floor, comb
import random
from pathlib import Path
from construct import (grid, antipodal, perfect, normalize, edge, sqdist, signature,
                       hungarian, lift_matching, compatible_branch, block_sign_colors,
                       stage_permutation, routing_branches)


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for a in range(n+1):
            for tail in compositions(n-a, k-1):
                yield (a,) + tail


def cumulative(probs):
    s = Q(0)
    out = []
    for p in probs:
        s += p
        out.append(s)
    assert s == 1
    return out


def quantile(cdf, u):
    return next(i for i, z in enumerate(cdf) if u < z)


def check_quantiles():
    total = 0
    for k in range(2, 7):
        u = [Q(1,k)]*k
        cu = cumulative(u)
        for counts in compositions(6,k):
            p = [Q(a,6) for a in counts]
            cp = cumulative(p)
            tv = sum(abs(a-b) for a,b in zip(p,u))/2
            breaks = sorted(set([Q(0)] + cu + cp))
            first = second = Q(0)
            for a,b in zip(breaks,breaks[1:]):
                mid = (a+b)/2
                diff = Q(abs(quantile(cp,mid)-quantile(cu,mid)),k)
                assert diff <= tv+Q(1,k)
                first += (b-a)*diff
                second += (b-a)*diff*diff
            assert first <= tv
            assert second <= tv*tv+tv/k
            total += 1
    print(f"exact one-dimensional rational quantile checks: {total} distributions")


def check_hungarian():
    rng = random.Random(20261201)
    count = 0
    for n in range(1,7):
        for _ in range(20):
            cost = [[rng.randrange(0,37) for _ in range(n)] for _ in range(n)]
            ass = hungarian(cost)
            val = sum(cost[i][j] for i,j in enumerate(ass))
            opt = min(sum(cost[i][j] for i,j in enumerate(p)) for p in permutations(range(n)))
            assert val == opt
            count += 1
    print(f"integer Hungarian vs exhaustive permutations: {count} matrices")


def all_matchings(vertices):
    if not vertices:
        yield ()
    else:
        a, *tail = vertices
        for j,b in enumerate(tail):
            for rest in all_matchings(tail[:j]+tail[j+1:]):
                yield ((a,b),)+rest


def canonical_colorings(n,r):
    """Restricted-growth strings: all partitions into <= r classes."""
    def visit(prefix,m):
        if len(prefix)==n:
            yield prefix
            return
        for j in range(min(m+2,r)):
            yield from visit(prefix+(j,),max(m,j))
    return visit((0,),0)


def check_quotients():
    for d,k in [(2,2),(3,2)]:
        X = grid(d,k)
        n = len(X)
        target = antipodal(X,k)
        Ms = tuple(all_matchings(list(range(n))))
        # This minimax of actual mean lengths is a small illustrative computation;
        # numerical values below are not used in any proof.
        lens = [sum(sqrt(sqdist(X[a],X[b])) for a,b in M)/(k*n/2) for M in Ms]
        for r in range(2,min(n,4)+1):
            count = 0
            max_min = max_lift = 0.0
            A = log(r*(r+1))
            B0 = sqrt(2*A+2*sqrt(2*d*A)/k)
            for colors in canonical_colorings(n,r):
                lift = lift_matching(X,target,colors)
                sig = signature(target,colors)
                assert perfect(lift,n) and signature(lift,colors)==sig
                actual = sum(sqrt(sqdist(X[a],X[b])) for a,b in lift)/(k*n/2)
                rms2 = Q(sum(sqdist(X[a],X[b]) for a,b in lift),(n//2)*k*k)
                assert float(rms2)<=B0*B0+1e-12
                best = min(v for M,v in zip(Ms,lens) if signature(M,colors)==sig)
                assert best<=actual+1e-12
                max_min = max(max_min,best)
                max_lift = max(max_lift,actual)
                count += 1
            print(f"quotients: d={d}, k={k}, r={r}, {count} partitions; "
                  f"worst optimal mean={max_min:.9f}, worst constructed mean={max_lift:.9f}")
    X = grid(3,2); n=len(X); count=0
    for colors in canonical_colorings(n,3):
        cs=Counter(colors)
        if len(cs) in (2,3) and max(cs.values())<=n//2:
            M=compatible_branch(X,colors)
            assert perfect(M,n) and all(colors[a]!=colors[b] for a,b in M)
            count+=1
    print(f"interclass matching lifts: {count} balanced 2/3-class partitions of 8 vertices")
    # All compatible cut families on four leaves, oriented away from leaf 0.
    X=grid(2,2); n=4
    sides=[frozenset(j for j in range(1,n) if mask & (1<<(j-1))) for mask in range(1,2**(n-1))]
    balanced=[p for p in canonical_colorings(n,3) if len(set(p)) in (2,3) and max(Counter(p).values())<=n//2]
    Ms=[compatible_branch(X,p) for p in balanced]
    count=0
    for mask in range(1<<len(sides)):
        cuts=[A for i,A in enumerate(sides) if mask & (1<<i)]
        if any(A&B and not (A<=B or B<=A) for A,B in combinations(cuts,2)):
            continue
        assert any(all(sum((a in A)!=(b in A) for a,b in M)==min(len(A),n-len(A)) for A in cuts) for M in Ms)
        count+=1
    print(f"all compatible cut families on 4 vertices: {count}")


def check_moments_and_colors():
    count=0
    for k in (2,4,6,8,10):
        one=Counter({2*i+1-k:1 for i in range(k)})
        law=Counter({0:1})
        var=Q(k*k-1,12*k*k)
        assert Q(1,16)<=var<=Q(1,12)
        for s in range(1,12):
            nextlaw=Counter()
            for x,c in law.items():
                for y,n in one.items():
                    nextlaw[x+y]+=c*n
            law=nextlaw
            z=k**s
            e2=sum(Q(c,z)*Q(x,2*k)**2 for x,c in law.items())
            e4=sum(Q(c,z)*Q(x,2*k)**4 for x,c in law.items())
            eabs=sum(Q(c,z)*abs(Q(x,2*k)) for x,c in law.items())
            assert e2==s*var and e4<=4*s*s*var*var
            assert eabs*eabs>=Q(s,4)*var
            if s%2:
                assert 0 not in law
            count+=1
    print(f"exact rational block moment checks: {count} (k,s) pairs")
    cases=0
    for d,k in [(1,2),(2,4),(3,2),(4,4),(5,2),(6,2),(7,2)]:
        X=grid(d,k); M=antipodal(X,k)
        for b in range(1,d+1):
            colors=block_sign_colors(X,k,b)
            assert set(colors)==set(range(1<<b))
            assert all(colors[a]^colors[z]==(1<<b)-1 for a,z in M)
            cases+=1
    print(f"block-sign surjectivity and antipodality: {cases} grid/level cases")


def components(M,T,n):
    p=list(range(n))
    def find(i):
        while p[i]!=i:
            p[i]=p[p[i]]
            i=p[i]
        return i
    for a,b in M+T:
        p[find(a)]=find(b)
    return len({find(i) for i in range(n)})


def check_branch_counts():
    X=grid(3,2); n=len(X); h=n//2; T=antipodal(X,2)
    count=0
    for t in (2,4,6):
        palette=[]
        for picks in product(range(t),repeat=h):
            colors=[None]*n
            for (a,b),c in zip(T,picks):
                colors[a],colors[b]=c,c^1
            palette.append(colors)
        for M in all_matchings(list(range(n))):
            c=components(M,T,n)
            u=len(set(M)&set(T))
            assert 2*c<=h+u
            hist=Counter(sum((colors[a]^1)!=colors[b] for a,b in M) for colors in palette)
            assert hist[0]==t**c
            for e in range(h+1):
                assert sum(hist[i] for i in range(e+1))<=t**(c+e)*sum(comb(h,i) for i in range(e+1))
            count+=1
    print(f"exact alternating-cycle coloring counts and deletion bounds: {count} matching/palette cases")


def check_routing():
    for d,k in [(1,2),(1,8),(2,4),(3,4),(3,6),(4,6)]:
        X=grid(d,k); n=len(X); T=antipodal(X,k)
        branches=routing_branches(X,k)
        positions=[a for a,b in T]
        targets=[b for a,b in T]
        for stage in range(k):
            odd=(stage%2==0)
            perm=stage_permutation(X,k,odd)
            assert sorted(perm)==list(range(n))
            assert all(perm[perm[i]]==i for i in range(n))
            new=[perm[p] for p in positions]
            used=Counter(edge(a,b) for a,b in zip(positions,new) if a!=b)
            assert max(used.values(),default=0)<=2
            assert set(used)<=set(branches[0 if odd else 1])
            assert len(set(new))==n//2
            positions=new
        assert positions==targets
        print(f"parallel reversal verified: d={d}, k={k}, N={n}, at most 2 traversals per stage edge")


def parameters():
    rows=[]
    for d,u in [(512,1),(4096,8),(65536,16),(1048576,128),(1048576,1024)]:
        r=1<<u
        A=log(r*(r+1))
        assert d>=ceil(32*A)
        k=2*ceil(sqrt(d/A)/2)
        B0=sqrt(2*A+2*sqrt(2*d*A)/k)
        lower=sqrt(d)/(2*(B0+1/256))
        upper=2*k
        rows.append((d,u,k,d*log2(k),512*d*(u+2),lower,upper))
        print(f"parameters: d={d}, log2 r={u}, k={k}, log2 N={d*log2(k):.3f}, "
              f"log2 q={512*d*(u+2)}, certified interval=[{lower:.6f}, {upper}]")
    lines=[r'\small\setlength{\tabcolsep}{4pt}',r'\begin{tabular}{rrrrrrr}',r'\toprule',
           r'$d$ & $u$ & $k$ & $\log_2 N$ & $\log_2 q$ & Lower & Upper \\',r'\midrule']
    for d,u,k,nlog,qlog,lo,hi in rows:
        lines.append(f'{d:,} & {u:,} & {k} & {nlog:,.0f} & {qlog:,} & {floor(lo*100)/100:.2f} & {hi} '+r'\\')
    lines.extend([r'\bottomrule',r'\end{tabular}'])
    Path(__file__).with_name('table.tex').write_text('\n'.join(lines)+'\n')


def main():
    check_quantiles()
    check_hungarian()
    check_quotients()
    check_moments_and_colors()
    check_branch_counts()
    check_routing()
    parameters()
    print("ALL CHECKS PASSED. Finite checks are not a substitute for the proofs.")

if __name__=='__main__':
    main()
