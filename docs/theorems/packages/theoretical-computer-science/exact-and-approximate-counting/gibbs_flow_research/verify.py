#!/usr/bin/env python3
"""Exact finite checks and reference integer-flow multiplicity compiler.

No external packages. This does not implement the imported FPRAS or the
polynomial-time convex optimizer. Enumeration is for tiny tests only.
"""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import ceil
from collections import Counter


def hinge(x, t, sign):
    return max(0, sign*(x-t))


def stage_bounds(U, q, t, sign):
    assert 0 <= t <= U and q >= 1 and sign in (-1, 1)
    Q = q-1
    return ((0,t+Q) if sign == 1 else (t,U+Q)), (0,Q)


def factor(x, q, t, sign):
    return max(0, q-hinge(x,t,sign))


def interpolate(eval_h, L, H, z0, K, eta):
    """Return (coefficient, threshold, sign) for the paper's interpolant."""
    K, eta = F(K), F(eta)
    assert L <= z0 <= H and eval_h(z0) == 0 and eta > 0
    result = []
    for sign, n in ((1, H-z0),(-1,z0-L)):
        v = lambda i: F(eval_h(z0+sign*i))
        points = {0,n}
        for j in range(1, int(K//eta)+1):
            level = j*eta
            if v(n) < level:
                break
            a,b=0,n
            while a<b:
                mid=(a+b)//2
                if v(mid)>=level: b=mid
                else: a=mid+1
            points.add(a)
            if a: points.add(a-1)
        points = sorted(points)
        previous = F(0)
        for a,b in zip(points,points[1:]):
            slope=(v(b)-v(a))/(b-a)
            assert slope >= previous
            if slope>previous:
                result.append((slope-previous,z0+sign*a,sign))
            previous=slope
    return result


def compiled_terms(terms, K, rho):
    """Each term is (coefficient, integer threshold, sign)."""
    P=len(terms)
    J=max(1,2*K,ceil(F(64*max(1,P)*K*K)/rho))
    return [(ceil(F(J)/a),t,s,J) for a,t,s in terms]


def expand_network(n, arcs, boxes, factors):
    """arcs: (tail,head,U), boxes: [L,H], factors: (q,t,sign,J) per arc.
    Output new vertex count, (tail,head,lower,upper) arcs, selector indices.
    Explicit expansion polynomial in expanded factor-description size.
    """
    edges, selectors = [], []
    def fresh():
        nonlocal n
        r=n; n+=1; return r
    for (u,v,U),(L,H),fs in zip(arcs,boxes,factors):
        stages=[(q,t,s) for q,t,s,J in fs for _ in range(J)]
        selectors.append(len(edges))
        if not stages and u!=v:
            edges.append((u,v,L,H)); continue
        cur=fresh(); edges.append((u,cur,L,H))
        if not stages:
            edges.append((cur,v,L,H)); continue
        for i,(q,t,s) in enumerate(stages):
            nxt=v if i==len(stages)-1 else fresh()
            (lo,hi),(rlo,rhi)=stage_bounds(U,q,t,s)
            edges.extend(((cur,nxt,lo,hi),(nxt,cur,rlo,rhi)))
            cur=nxt
    return n,edges,selectors


def feasible_flows(n, edges, balance):
    for f in product(*(range(l,u+1) for _,_,l,u in edges)):
        b=[0]*n
        for (u,v,_,_),x in zip(edges,f):
            b[u]-=x; b[v]+=x
        if b==list(balance): yield f


def port_table(n, edges, balance, f):
    """For loopless graph, produce exact row/column encoding."""
    rows=[]; margins=list(balance)
    for (u,v,l,h),x in zip(edges,f):
        assert u!=v and l<=x<=h
        # b' = b-D*l; row tail c-(x-l), head x-l
        margins[u]+=l; margins[v]-=l
        margins[u]+=h-l
        row=[0]*n; row[u]=h-x; row[v]=x-l; rows.append(row)
    assert [sum(row) for row in rows]==[h-l for _,_,l,h in edges]
    assert [sum(row[v] for row in rows) for v in range(n)]==margins
    return rows


def check_gadgets():
    cases=0
    for U in range(9):
        for q in range(1,11):
            for t in range(U+1):
                for x in range(U+1):
                    for s in (-1,1):
                        (lo,hi),(rlo,rhi)=stage_bounds(U,q,t,s)
                        count=sum(lo<=x+y<=hi for y in range(rlo,rhi+1))
                        assert count==factor(x,q,t,s)
                        cases+=1
    return cases


def check_interpolation():
    cases=0
    # All sorted length-five slope strings from a seven-value alphabet.
    for ds in combinations_with_replacement(range(-3,4),5):
        vals=[F(0)]
        for d in ds: vals.append(vals[-1]+F(d,3))
        z0=min(range(6),key=vals.__getitem__)
        vals=[v-vals[z0] for v in vals]; K=max(vals)
        for eta in (F(1,8),F(2,3),F(2)):
            ts=interpolate(vals.__getitem__,0,5,z0,K,eta)
            for x,v in enumerate(vals):
                g=sum((a*hinge(x,t,s) for a,t,s in ts),F(0))
                assert v<=g<=v+eta and g<=K
                cases+=1
    # Succinct, exponentially long integer domain.
    H=2**120; z0=H//2; ev=lambda x:F((x-z0)**2,H**2)
    ts=interpolate(ev,0,H,z0,1,F(1,16))
    for i in range(101):
        x=H*i//100
        g=sum((a*hinge(x,t,s) for a,t,s in ts),F(0))
        assert ev(x)<=g<=ev(x)+F(1,16)
        cases+=1
    return cases,len(ts)


def check_approx():
    cases=0
    # Check the two exact rational bounds that certify the analytic log error.
    for K in range(1,6):
        for den in (1,2,5,101,2**80):
            for num in range(1,8):
                a=F(num,den)
                for h in (0,1,2,3,2**40):
                    if a>K or a*h>K: continue
                    for J in (2*K,7*K,100*K):
                        q=ceil(F(J)/a); u=F(h,q)
                        assert 0<=u<=F(1,2) and q>h
                        term1=(a-F(J,q))*h; term2=J*u*u
                        assert 0<=term1<=F(K*K,J)
                        assert 0<=term2<=F(K*K,J)
                        cases+=1
    return cases


def check_global():
    cases=0; lifts=0
    for sign1,sign2 in product((-1,1),repeat=2):
        arcs=[(0,1,2),(0,1,2)]
        boxes=[(0,2),(0,2)]
        fs=[[(2,1,sign1,1)],[(3,1,sign2,1)]]
        n,edges,sels=expand_network(2,arcs,boxes,fs)
        for total in range(5):
            b=[-total,total]+[0]*(n-2)
            cnt=Counter()
            for f in feasible_flows(n,edges,b):
                cnt[tuple(f[i] for i in sels)]+=1
                port_table(n,edges,b,f); lifts+=1
            for x,y in feasible_flows(2,[(0,1,0,2)]*2,[-total,total]):
                assert cnt[x,y]==factor(x,2,1,sign1)*factor(y,3,1,sign2)
                cases+=1
            assert all(sum(k)==total for k in cnt)
    # A loop, positive lower bound, and a repeated factor.
    n,edges,sels=expand_network(1,[(0,0,2)],[(1,2)],[[(2,1,-1,2)]])
    cnt=Counter(tuple(f[i] for i in sels) for f in feasible_flows(n,edges,[0]*n))
    assert cnt=={(1,):4,(2,):4}
    return cases+2,lifts+sum(cnt.values())


def check_potentials():
    # Two parallel arcs: the individual raw minima are not jointly feasible.
    # C(x,y)=10^40*x + (10^40+1)*y, x+y=2, optimum (2,0).
    p=10**40; fstar=(2,0)
    for x,y in ((0,2),(1,1),(2,0)):
        h0=p*x-p*fstar[0]-p*(x-fstar[0])
        h1=(p+1)*y-p*y
        assert h0==0 and h1>=0
        assert h0+h1==p*x+(p+1)*y-2*p
    return 3


if __name__=='__main__':
    print('Two-arc fibre identities:',check_gadgets())
    c,h=check_interpolation();print('Exact interpolation checks:',c,'; 121-bit domain hinges:',h)
    print('Rational log-error certificate checks:',check_approx())
    c,n=check_global();print('Global projected fibre checks:',c,'; enumerated lifts:',n)
    print('Huge cancelling energy checks:',check_potentials())
    print('PASS. Finite checks only; the mathematical proof is in paper.tex.')
