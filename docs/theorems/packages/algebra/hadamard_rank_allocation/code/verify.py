#!/usr/bin/env python3
"""Exact checks of the new exponent-level selection and obstruction arguments.

The checker uses only the standard library. It never constructs the source
simultaneous-crossing tensors and does not test the imported EP or SC theorems.
All energies, budgets, and Gram certificates are fractions.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
SIGNS = (1, -1)

def qs(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'

def words(h):
    return list(product(SIGNS, repeat=h))

def row(word):
    # Low bit gives the first (bottom-level) round.
    return tuple(prod_int(word[j] for j in range(len(word)) if (i >> j)&1)
                 for i in range(1 << len(word)))

def prod_int(values):
    p = 1
    for x in values: p *= x
    return p

def mean_budget(b, prefix):
    leaves = [v for w,v in b.items() if w[:len(prefix)] == prefix]
    return sum(leaves, F(0))/len(leaves)

def padded_budgets(h, permitted, caps, eta=F(1, 100)):
    w = words(h)
    assert set(permitted) == set(caps)
    m = len(permitted)
    assert 1 <= m <= len(w)
    return {s: caps[s] if m == len(w) else
            (caps[s]+eta if s in caps else -m*eta/(2*(len(w)-m)))
            for s in w}

def make_schedule(k, kind='balanced'):
    """Current block lists, represented by indices; each round pairs disjoint blocks."""
    rounds = []
    n = k
    while n > 1:
        pairs = [(i,i+1) for i in range(0,n-1,2)] if kind == 'balanced' else [(0,1)]
        rounds.append(pairs)
        n -= len(pairs)
    return rounds

def run_budget_game(t, budgets, lam, kind='balanced'):
    """Run the exact conditional mean game along one adversarial tuple path."""
    t = list(map(F,t)); n = len(t)
    schedule = make_schedule(n,kind)
    assert set(budgets) == set(words(len(schedule)))
    q = [x*x for x in t]; blocks = [{i:1} for i in range(n)]
    prefix = (); trace = []
    assert sum(q) <= mean_budget(budgets,prefix)
    lam = iter(lam)
    for pairs in schedule:
        old = sum(q)
        params = [F(next(lam)) for _ in pairs]
        assert all(-1 <= l <= 1 for l in params)
        D = sum(((q[i]+q[j])*l for (i,j),l in zip(pairs,params)),F(0))
        assert (old+D+old-D)/2 == old
        assert (mean_budget(budgets,prefix+(1,))+mean_budget(budgets,prefix+(-1,)))/2 == mean_budget(budgets,prefix)
        good = [s for s in SIGNS if old+s*D <= mean_budget(budgets,prefix+(s,))]
        assert good
        s = good[0]
        newq = []; newblocks = []; paired = {i for p in pairs for i in p}
        for (i,j),l in zip(pairs,params):
            e = (q[i]+q[j])*(1+s*l)
            assert e >= 0
            newq.append(e)
            newblocks.append({**blocks[i], **{x:s*z for x,z in blocks[j].items()}})
        for i in range(len(q)):
            if i not in paired:
                newq.append(q[i]);newblocks.append(blocks[i])
        assert sum(newq) == old+s*D
        prefix += (s,)
        assert sum(newq) <= mean_budget(budgets,prefix)
        trace.append({'prefix': ''.join('+' if x==1 else '-' for x in prefix),
                      'lambdas':list(map(qs,params)), 'energy':qs(sum(newq)),
                      'conditional_budget':qs(mean_budget(budgets,prefix))})
        q,blocks=newq,newblocks
    assert len(q)==1 and 0 <= q[0] <= budgets[prefix]
    assert budgets[prefix] >= 0  # forbidden leaf cannot be used
    assert len(blocks[0]) == n
    s = tuple(blocks[0][i] for i in range(n))
    if kind=='balanced' and n & (n-1) == 0:
        assert s==row(prefix)
    if kind=='sequential':
        assert s==(1,)+prefix
    assert next(lam,None) is None
    return prefix,q[0],trace

def make_random_caps(rng, t, kind):
    J = 1<<len(make_schedule(len(t),kind)); w=words(J.bit_length()-1)
    M=rng.randint(1,J); chosen=rng.sample(w,M)
    v=[F(rng.randint(0,30)) for _ in chosen]
    if not sum(v): v[0]=F(1)
    S=sum(x*x for x in t)
    caps={s: J*S*x/sum(v) for s,x in zip(chosen,v)}
    assert sum(caps.values())==J*S
    return padded_budgets(J.bit_length()-1,chosen,caps)

def all_cuts(k):
    return [(1,)+s for s in words(k-1)]

def overlap(t,s,r):
    return sum((x*a*b for x,a,b in zip(t,s,r)),F(0))

def norms2(t, cuts, p):
    return [sum((w*overlap(t,s,r)**2 for w,r in zip(p,cuts)),F(0)) for s in cuts]

def certificate(t,cuts,b):
    L2=sum(t)**2; gap=(L2-sum(b))/len(b)
    assert gap>0
    p=[(x+gap)/L2 for x in b]
    assert sum(p)==1 and all(x>0 for x in p)
    q=norms2(t,cuts,p)
    assert all(y>x for y,x in zip(q,b))
    # Independently form the weighted Gram matrix G = sum p*(t*s)(t*s)^T.
    G=[[sum((w*t[i]*t[j]*s[i]*s[j] for w,s in zip(p,cuts)),F(0))
        for j in range(len(t))] for i in range(len(t))]
    assert all(G[i][i]==t[i]**2 for i in range(len(t)))
    for s,q_s in zip(cuts,q):
        assert q_s == sum((s[i]*G[i][j]*s[j] for i in range(len(t)) for j in range(len(t))),F(0))
    return p,q

def rigid_certificate(t,cuts,b):
    L2=sum(t)**2; assert sum(b)==L2
    p=[x/L2 for x in b]; q=norms2(t,cuts,p)
    active=[i for i,x in enumerate(b) if x>0]
    if all(overlap(t,cuts[i],cuts[j])==0 for i,j in combinations(active,2)):
        return None
    i=next(i for i in active if q[i]>b[i])
    delta=min(p[i],(q[i]-b[i])/L2)/2
    assert delta>0
    p=[x-delta if j==i else x+delta/(len(b)-1) for j,x in enumerate(p)]
    q=norms2(t,cuts,p)
    assert sum(p)==1 and min(p)>=0 and all(x>y for x,y in zip(q,b))
    return p,q

def det(A):
    A=[list(map(F,r)) for r in A]; n=len(A); ans=F(1)
    for j in range(n):
        k=next((i for i in range(j,n) if A[i][j]),None)
        if k is None: return F(0)
        if k!=j: A[j],A[k]=A[k],A[j];ans=-ans
        pivot=A[j][j];ans*=pivot
        for i in range(j+1,n):
            f=A[i][j]/pivot
            for l in range(j+1,n): A[i][l]-=f*A[j][l]
            A[i][j]=0
    return ans

def gram_three(t,b):
    cuts=all_cuts(3); B=sum(b)/4; S=sum(x*x for x in t)
    G=[[F(0) for _ in t] for _ in t]
    for i in range(3): G[i][i]=t[i]**2
    for i,j in combinations(range(3),2):
        G[i][j]=G[j][i]=sum((x*s[i]*s[j] for x,s in zip(b,cuts)),F(0))/8
    minors=[det([[G[i][j] for j in J] for i in J]) for m in range(1,4) for J in combinations(range(3),m)]
    for s,x in zip(cuts,b):
        q=sum((s[i]*G[i][j]*s[j] for i in range(3) for j in range(3)),F(0))
        assert q==S+x-B
    return G,minors

def main():
    rng=Random(20261201); stats={}
    # All dyadic rows: orthogonality and pattern uniqueness, including k=1.
    orth=0
    for h in range(8):
        rows=[row(w) for w in words(h)]; k=1<<h
        assert len(set(rows))==k
        assert all(s[0]==1 for s in rows)
        for s,r in combinations(rows,2):
            assert sum(a*b for a,b in zip(s,r))==0;orth+=1
    stats['orthogonal_row_pair_checks']=orth

    # Exhaustive four-wire games, 27 adversarial tuples for every one of 15
    # nonempty allowed subsets and several nonuniform rational allocations.
    k=4;w=words(2);exhaustive=0
    for m in range(1,5):
        for C in combinations(w,m):
            for weights in ([1]*m,list(range(1,m+1)),[0]*(m-1)+[1]):
                caps={s:F(16*x,sum(weights)) for s,x in zip(C,weights)}
                b=padded_budgets(2,C,caps)
                for lam in product((-1,0,1),repeat=3):
                    s,q,_=run_budget_game([1]*4,b,lam)
                    assert s in C;exhaustive+=1
    stats['exhaustive_four_wire_games']=exhaustive

    # Larger dyadic and sequential games; every check is rational, not float.
    random_games=0
    for kind,sizes in [('balanced',[1,2,4,8,16,32,64]),('sequential',[1,2,3,4,5,6,7,8,9])]:
        for k in sizes:
            for _ in range(40):
                t=[F(rng.randint(0,18),rng.randint(1,7)) for i in range(k)]
                if not sum(t):t[0]=F(1)
                b=make_random_caps(rng,t,kind)
                lam=[F(rng.randint(-9,9),9) for i in range(k-1)]
                run_budget_game(t,b,lam,kind);random_games+=1
    stats['random_exact_budget_games']=random_games

    # Signed Gram lower certificates; rigidity certificates with zero caps allowed.
    lower_n=rigid_n=orth_n=0
    for k in range(2,8):
        for _ in range(70):
            t=[F(rng.randint(1,9),rng.randint(1,5)) for i in range(k)]
            C=rng.sample(all_cuts(k),rng.randint(1,min(9,1<<(k-1))))
            w=[F(rng.randint(0,9)) for _ in C]
            if not sum(w):w[0]=F(1)
            L2=sum(t)**2;b=[L2*x/sum(w) for x in w]
            certificate(t,C,[F(99,100)*x for x in b]);lower_n+=1
            res=rigid_certificate(t,C,b)
            if res:rigid_n+=1
            else:orth_n+=1
    stats.update({'strict_subsphere_gram_certificates':lower_n,'nonorthogonal_sphere_rigidity_certificates':rigid_n,
                  'sphere_cases_with_orthogonal_active_rows':orth_n})

    groups_n=exact_n=0
    for k in range(1,101):
        for M in range(1,k+1):
            g=1<<(M-1).bit_length();a,r=divmod(k,g)
            S=(g-r)*a*a+r*(a+1)**2
            assert g*S==k*k+r*(g-r)
            assert 4*r*(g-r)<=g*g and g<=2*M
            if r==0:exact_n+=1
            groups_n+=1
    stats['grouping_identities']=groups_n;stats['exact_divisible_cases']=exact_n

    # The exact local four-budget example and 180 diagonally dominant cases.
    t=list(map(F,(1,2,3))); b=list(map(F,(10,13,15,18)))
    G,mins=gram_three(t,b);assert min(mins)>0 and det(G)==F(315,16)
    G2,mins2=gram_three(t,[x-1 for x in b]);assert G2==G and mins2==mins
    local=0
    for _ in range(180):
        t=[F(rng.randint(1,6)) for i in range(3)];S=sum(x*x for x in t);m=min(x*x for x in t)
        c=[F(rng.randint(-6,6),24)*m for _ in range(3)]
        b=[S+sum((q*s[i]*s[j] for q,(i,j) in zip(c,combinations(range(3),2))),F(0)) for s in all_cuts(3)]
        assert max(abs(x-S) for x in b)<=m
        _,minors=gram_three(t,b);assert min(minors)>=0;local+=1
    stats['three_wire_gram_checks']=local+2

    b={w:F(x) for w,x in zip(words(2),(F(9,2),F(11,2),F(15,2),-1))}
    s,q,trace=run_budget_game([1]*4,b,[1,0,F(1,2)])
    assert s==(-1,1) and q==3
    report={'status':'PASS','arithmetic':'fractions.Fraction; no numerical tolerances',
            'scope':'Finite exponent-level checks only; not verification of EP, SC, or coefficient tensors.',
            'counts':stats,'worked_branch':trace,'four_budget_example':{'rates':[1,2,3],
            'squared_caps':[10,13,15,18],'gram':[[qs(x) for x in r] for r in G],
            'determinant':qs(det(G))},'dyadic_example':{'k':8,'M':3,'squared_caps':[16,20,28],'sum':64}}
    out=ROOT/'verification'/'checks.json';out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
