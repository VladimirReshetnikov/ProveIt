#!/usr/bin/env python3
"""Exact finite checks for the matching-cut channel. No dependencies.
The logarithms and asymptotic ratios printed are numerical illustrations only.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, log, sqrt, pi
import json
from pathlib import Path


def odd_masks(N):
    return [u for u in range(1 << N) if u.bit_count() % 2]


def matchings(N, edges):
    adj = [set() for _ in range(N)]
    for a,b in edges:
        adj[a].add(b); adj[b].add(a)
    def rec(vs):
        if not vs:
            yield ()
            return
        a = min(vs)
        for b in sorted(adj[a] & vs):
            for rest in rec(vs-{a,b}):
                yield ((a,b),)+rest
    return list(rec(set(range(N))))


def crosses(u,e):
    a,b=e
    return ((u>>a)^(u>>b))&1


def centered_moments(vals):
    n=len(vals)
    return [sum(x**k for x in vals)/n for k in range(1,5)]


def f(x):
    return x*log(x) if x else 0.0


def exact_case(N, edges, name, special=None):
    ms=matchings(N, edges); us=odd_masks(N); L=len(us); m=N//2
    b=F(m,2); rho=F(1,2); a=1-rho; mu=b-a; tstar=a/b
    cuts={e:[crosses(u,e) for u in us] for e in edges}
    assert all(sum(z)==L//2 for z in cuts.values())
    # Twice centered counts are integers; normalization and central moments
    # are checked without floating point arithmetic.
    ds=[]
    expmom=[0,F(m,4),0,F(3*m*m-2*m,16)]
    for M in ms:
        D=[sum(cuts[e][i] for e in M) for i in range(L)]
        assert all(d>=1 and d%2==1 for d in D)
        assert sum(D)==b*L
        centered=[2*d-m for d in D]
        assert [F(sum(x**k for x in centered),L*2**k) for k in range(1,5)]==expmom
        ds.append(D)
    # Edge decoder formula plus threshold, below-threshold and above-threshold
    # noise mixtures checked for every entry of three representative columns.
    noise_values=[F(0),tstar/3,tstar,(1+tstar)/2,F(1)]
    for M,D in zip(ms[:3],ds[:3]):
        for d in D:
            w=(d-a)/(L*mu); w1=F(2*d,m*L); unif=F(1,L)
            assert w>0 and w1==F(d,L*b)
            assert (1-tstar)*w+tstar*unif==w1
            for t in noise_values:
                mixed=(1-t)*w+t*unif
                if t<1:
                    at=(a-t*b)/(1-t)
                    assert mixed==(d-at)/(L*(b-at))
                if t>=tstar:
                    h=(1-t)/(1-tstar)
                    assert mixed==h*w1+(1-h)*unif
    # Check the uniform distribution and a biased two-matching mixture.
    pis=[('uniform', [F(1,len(ms))]*len(ms))]
    if len(ms)>1:
        pis.append(('biased',[F(2,3),F(1,3)]+[F(0)]*(len(ms)-2)))
    if special is not None:
        sset=set(special)
        assert len(sset)==3 and sset.issubset(set(ms))
        pis.append(('three_disjoint_matchings',[F(1,3) if M in sset else F(0) for M in ms]))
    details=[]
    for pname,p in pis:
        support=[(M,D,pr) for M,D,pr in zip(ms,ds,p) if pr]
        marg={e:sum((pr for M,_,pr in support if e in M),F(0)) for e in edges}
        assert sum(marg.values())==m
        assert all(sum(marg[e] for e in edges if v in e)==1 for v in range(N))
        s=sum(v*v for v in marg.values())
        tri=sum((marg.get((i,j),0)*marg.get((i,k),0)*marg.get((j,k),0)
                 for i,j,k in combinations(range(N),3)),F(0))
        den=1
        from math import lcm
        for _,_,pr in support: den=lcm(den,pr.denominator)
        weight=[(D,int(pr*den)) for _,D,pr in support]
        nums=[sum((2*D[i]-m)*w for D,w in weight) for i in range(L)]
        avgmom=[F(sum(x**k for x in nums),L*(2*den)**k) for k in range(1,5)]
        assert avgmom[0]==0 and avgmom[1]==s/4
        assert avgmom[2]==-F(3,4)*tri and abs(avgmom[2])<=F(N,8)
        assert avgmom[3]<=expmom[3]
        first=sum(f(float((d-a)/mu)) for d in ds[0])/L
        second=sum(f(float(1+F(z,2*den)/mu)) for z in nums)/L
        I=first-second
        pred=(m-s)/(8*mu*mu)
        details.append(dict(prior=pname,norm2=str(s),triangle_sum=str(tri),
                            exact_moments=[str(x) for x in avgmom],
                            mutual_information_nats=I,leading_formula=float(pred)))
    return dict(graph=name,N=N,edges=len(edges),matchings=len(ms),odd_sets=L,
                exact_moment_entries=len(ms)*L,priors=details)


def complete_summary(N):
    m=N//2; b=F(m,2); a=F(1,2); mu=b-a
    # Exact TV calculation for the parity-conditioned binomial, independent of graph.
    denom=2**(m-1)
    assert sum(comb(m,j) for j in range(1,m+1,2))==denom
    tv=sum((comb(m,j)*abs(F(j)-b) for j in range(1,m+1,2)),F(0))/(2*mu*denom)
    tstar=a/b
    # Symmetry and concavity imply uniform input is optimal on K_N;
    # use the distribution of odd cut sizes and mean number of crossings.
    r1=sum(comb(m,j)*f(float((j-a)/mu)) for j in range(1,m+1,2))/denom
    r2=sum(comb(N,k)*f(float((F(k*(N-k),N-1)-a)/mu))
           for k in range(1,N,2))/2**(N-1)
    cap=r1-r2
    pred=(m-F(N,2*(N-1)))/(8*mu*mu)
    return dict(N=N,tv_exact=str(tv),tv=float(tv),tv_scaled=float(tv)*sqrt(pi*N),
                noise_threshold=str(tstar),threshold_tv=float(tstar*tv),
                capacity_nats=cap,N_times_capacity=N*cap,quadratic_formula=float(pred))


def main():
    N=10; complete=list(combinations(range(N),2))
    cases=[exact_case(N,complete,'K10')]
    # Hexagonal prism: three edge-disjoint perfect matchings form a 1/3 marginal prior.
    h=6; N=2*h
    rungs=tuple((i,i+h) for i in range(h))
    cycle=lambda t: tuple(sorted(tuple(sorted((j,(j+1)%h))) for j in range(t,h,2)))
    horizontal=[]
    for t in (0,1):
        c=cycle(t); horizontal.append(tuple(sorted(c+tuple((a+h,b+h) for a,b in c))))
    ed=sorted(set(rungs+horizontal[0]+horizontal[1]))
    cases.append(exact_case(N,ed,'hexagonal prism',[tuple(sorted(rungs)),*horizontal]))
    assert cases[1]['priors'][-1]['norm2']=='2'
    summaries=[complete_summary(N) for N in (10,20,40,80,160,320)]
    report=dict(status='all exact assertions passed',rho='1/2',cases=cases,
                complete_graph_scaling=summaries,
                scope='Exact rational finite identities; logarithmic information values and scaling are numerical illustrations, not asymptotic or PSD-rank proofs.')
    Path(__file__).with_name('verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report['status'])
    for c in cases: print(c['graph'],c['matchings'],'matchings,',c['exact_moment_entries'],'cut/matching entries')
    for c in summaries: print('N=%3d  N*C=%.7f   sqrt(pi*N)*TV=%.7f'%(c['N'],c['N_times_capacity'],c['tv_scaled']))

if __name__=='__main__': main()
