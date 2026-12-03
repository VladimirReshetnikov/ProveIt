#!/usr/bin/env python3
"""Exact arithmetic checks for weighted planar three-cluster formula.
No external packages. Tests are illustrations, not proofs of the geometry.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import sqrt


def g2(a,b,c):
    """Square of the circumradius-law exponent, allowing empty groups."""
    a,b,c=sorted((a,b,c))
    if c>=a+b:
        return Q((a+b)**2)
    if c*c>=a*a+b*b:
        return Q(c*c)
    # Heron: 16 area^2 = (a+b+c)(-a+b+c)(a-b+c)(a+b-c).
    return Q(4*a*a*b*b*c*c,(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c))


def planar_dp(weights):
    """Exact squared optimum and assignment (0,1,2) attaining it."""
    states={(0,0): ()}
    S=sum(weights)
    for w in weights:
        nxt={}
        for (a,b), p in states.items():
            for state, group in (((a+w,b),0),((a,b+w),1),((a,b),2)):
                nxt.setdefault(state,p+(group,))
        states=nxt
    (a,b),assignment=max(states.items(),key=lambda kv:g2(*kv[0],S-sum(kv[0])))
    return g2(a,b,S-a-b),assignment


def approx(weights, eps):
    """FPTAS: exact squared value of a partition, plus its assignment."""
    weights=list(map(Q,weights)); eps=Q(eps)
    assert 0<eps<1 and len(weights)>=2 and min(weights)>0
    S=sum(weights); M=max(weights); r=len(weights)
    if 2*M>=S:
        j=weights.index(M); p=tuple(0 if i==j else 1 for i in range(r))
    else:
        delta=eps*S/(3*r)
        rounded=[int(w//delta) for w in weights]
        _,p=planar_dp(rounded)
    sums=[sum(w for w,j in zip(weights,p) if j==k) for k in range(3)]
    return g2(*sums),p


def pentagon_certificate():
    # Edges of a pentagon split into a horizontal segment, a vertical
    # segment, and a triangle, each a closed walk.  Normalize perimeter.
    e=[(Q(2),Q(0)),(Q(3),Q(4)),(Q(0),Q(1)),(Q(-5),Q(0)),(Q(0),Q(-5))]
    parts=[[(2,0),(0,0),(0,0),(-2,0),(0,0)],
           [(0,0),(0,0),(0,1),(0,0),(0,-1)],
           [(0,0),(3,4),(0,0),(-3,0),(0,-4)]]
    P=18; perimeters=[4,2,12]
    def path(edges):
        out=[(Q(0),Q(0))]
        for a,b in edges:
            u,v=out[-1]; out.append((u+a,v+b))
        assert out[-1]==out[0]
        return out[:-1]
    orig=path(e); ys=[path([(Q(P,p)*a,Q(P,p)*b) for a,b in es]) for p,es in zip(perimeters,parts)]
    for y in ys: assert 2<=len(set(y))<=3
    for i,x in enumerate(orig):
        assert all(x[k]==sum(Q(p,P)*y[i][k] for p,y in zip(perimeters,ys)) for k in range(2))
    print('Exact labeled pentagon decomposition certificate passed (two segments, one triangle; all normalized perimeters 18).')


def brute(weights):
    return max(g2(*(sum(w for w,k in zip(weights,p) if k==j) for j in range(3)))
               for p in product(range(3),repeat=len(weights)))


def cut(weights):
    sums={0}
    for w in weights:
        sums |= {x+w for x in sums}
    S=sum(weights)
    return max(min(x,S-x) for x in sums)


def upper2(weights):
    S=sum(weights); B=cut(weights)
    return Q(2*B*(S-B),S)**2


def test():
    print('Equal weights: exact planar exponent, general upper bound')
    for r in range(2,32):
        v,p=planar_dp([1]*r)
        m=r//2
        target=Q(m*m) if r%2==0 else Q(4*m**4,4*m*m-1)
        assert v==target,(r,v,target)
        assert v<=upper2([1]*r)
        if r<=15 or r==31:
            print(f'r={r:2d}: E^2={v!s:>10}; E={sqrt(v):.10f}; upper={sqrt(upper2([1]*r)):.10f}')
    rng=Random(20261203)
    for i in range(140):
        w=[rng.randint(1,12) for _ in range(rng.randint(2,7))]
        v,p=planar_dp(w); S=sum(w); B=cut(w)
        assert v==brute(w)
        assert Q(B*B)<=v<=upper2(w)
        assert (v==Q(S*S,4))==(2*B==S)
        assert v==g2(*(sum(x for x,j in zip(w,p) if j==k) for k in range(3)))
        if 2*max(w)>=S: assert v==Q((S-max(w))**2)
        eps=Q(1,4)
        av,ap=approx(w,eps)
        assert (1-eps)**2*v<=av<=v
    print('140 seeded positive integer profiles: DP agrees with exhaustive enumeration; cut, upper, balance and FPTAS checks pass.')
    pentagon_certificate()
    # Verify explicit odd-order triangles analytically reduced to identities;
    # floating check of cost from coordinates is supplemental.
    for m in range(1,101):
        A=sqrt(4*m*m-1); t=2*A/(A*A-1); p=1/A
        cost=2*m*sqrt(1+p*p)+t-p
        width=1+sqrt(1+t*t)
        assert t>=p
        assert abs(cost/width-2*m*m/A)<1e-10
    print('100 explicit extremizing triangle coordinate checks passed.')
    for w in ([1,1,1,1,1],[2,3,3,4],[1,1,1,1,7],[2,2,2,3,3,3],[1,2,4,8,16]):
        v,p=planar_dp(w)
        sums=[sum(a for a,j in zip(w,p) if j==k) for k in range(3)]
        print(f'w={w}, cluster sums={sums}, E^2={v}, cut={cut(w)}')
    print('PASS')

if __name__=='__main__': test()
