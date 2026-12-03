#!/usr/bin/env python3
"""Exact finite demonstrations of the two effective fractal constructions.
No solver, oracle or arithmetic compiler is implemented here.
Python 3.10+, standard library only.
"""
from fractions import Fraction as F
from itertools import product
import json


def digits(q, n):
    """Finite rational truncations D_{q,n}."""
    assert 0 < q <= 1 and n >= 0
    B, M = 2**q.denominator, 2**q.numerator
    return {sum((F(d, B**h) for h, d in enumerate(word, 1)), F(0))
            for word in product(range(M), repeat=n)}


def slot(j):
    return F(1, 2**(j+4)), F(1, 2**(j+6))


def level(R, j, t):
    """R is a total decidable matrix of forall n exists u R(j,n,u)."""
    return next((n for n in range(t) if not any(R(j,n,u) for u in range(t+1))), t)


def activation_stage(R, q, t):
    out = {F(0)}
    for j in range(t+1):
        a, b = slot(j)
        out.update(a+b*x for x in digits(q(j), level(R,j,t)))
    return out


def word(sigma, tau):
    assert len(sigma) == len(tau)
    assert all(n >= 0 for n in sigma) and all(b in (0,1) for b in tau)
    return tuple(b for n, bit in zip(sigma,tau) for b in ((0,)*n+(1,bit)))


def parse(w):
    ns, bs = [], []
    n = 0
    i = 0
    while i < len(w):
        if w[i] == 0:
            n += 1
            i += 1
        else:
            if i+1 == len(w):
                return tuple(ns), tuple(bs), n, True
            ns.append(n)
            bs.append(w[i+1])
            n = 0
            i += 2
    return tuple(ns), tuple(bs), n, False


def code(w):
    return sum((F(b, 2*3**(j*j)) for j,b in enumerate(w,1)),F(0))


def nodes_bounded(T, budget):
    """All tree nodes with sum(n_i+2) <= budget, for a prefix-closed T."""
    def walk(sigma, remaining):
        if not T(sigma):
            return
        yield sigma
        for n in range(max(0,remaining-1)):
            yield from walk(sigma+(n,),remaining-n-2)
    return walk((),budget)


def tree_net(T, m):
    """The proved finite net F_m (rational set, not just approximate values)."""
    return {code(word(s,t)) for s in nodes_bounded(T,m+1)
            for t in product((0,1),repeat=len(s))}


def test_activation():
    R = lambda j,n,u: (j==0 or n < 2) and u==n+1
    q = lambda j: F(1,2) if j%2==0 else F(1)
    for a,b in [(1,2),(2,3),(1,1)]:
        qq=F(a,b)
        last=digits(qq,0)
        for n in range(1,5):
            curr=digits(qq,n)
            assert last <= curr
            assert len(curr)==(2**qq.numerator)**n
            assert all(0<=x<1 for x in curr)
            last=curr
    for j in range(20):
        a,b=slot(j); c,d=slot(j+1)
        assert 0<c<c+d<a<a+b<=F(1,4)
    levels={str(j):[level(R,j,t) for t in range(9)] for j in range(3)}
    assert levels['0']==list(range(9))
    assert levels['1']==[0,1,2,2,2,2,2,2,2]
    last=set()
    stage_sizes=[]
    for t in range(9):
        cur=activation_stage(R,q,t)
        assert last<=cur and 0 in cur and all(0<=x<=F(1,4) for x in cur)
        stage_sizes.append(len(cur)); last=cur
    return {'levels':levels,'stage_sizes':stage_sizes,'rational_Cantor_digits':'passed','disjoint_slots':'passed'}


def test_trees():
    # A well-founded tree with arbitrarily long finite branches, a single
    # infinite branch, and a full (infinitely branching) tree.  The finite
    # checks do not establish the general well-foundedness theorem.
    trees = {
        'decreasing': lambda s: all(x>y for x,y in zip(s,s[1:])),
        'zero_branch': lambda s: all(x==0 for x in s),
        'full': lambda s: True,
    }
    stats={}
    for name,T in trees.items():
        counts=[]; checked=0
        long_words=[]
        for s in nodes_bounded(T,12):
            for t in product((0,1),repeat=len(s)):
                w=word(s,t)
                assert parse(w)==(s,t,0,False)
                x=code(w)
                assert 0<=x<=F(1,4)
                long_words.append((s,t,w,x))
        assert len({w for _,_,w,_ in long_words})==len({x for *_,x in long_words})
        for m in range(1,9):
            net=tree_net(T,m); counts.append(len(net))
            bound=F(1,4*3**(m*m))
            assert 0 in net and bound<F(1,2**m)
            for s,t,w,x in long_words:
                l=0; used=0
                for n in s:
                    if used+n+2>m+1: break
                    used+=n+2; l+=1
                v=word(s[:l],t[:l]); y=code(v)
                assert y in net and abs(x-y)<=bound
                assert (w+(0,)*m)[:m]==(v+(0,)*m)[:m]
                checked+=1
        stats[name]={'finite_words':len(long_words),'net_cardinalities_m_1_to_8':counts,'exact_prefix_net_checks':checked}
    return stats


if __name__=='__main__':
    print(json.dumps({'activation':test_activation(),'tree_coding':test_trees(),
                      'status':'all finite exact checks passed',
                      'scope':'no full DPRM compiler, no octic generated, no undecidability test'},indent=2))
