#!/usr/bin/env python3
"""Exact finite tests; they are not a proof of the general theorem."""
from compiler import *
import random
from itertools import combinations_with_replacement

# Q(sqrt(2)) multiplication used for exact algebraic witness tests.
def qmul(a,b):
    return (a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def qeval(p,x):
    ans=(R(0),R(0))
    for k,v in p.items():
        t=(v,R(0))
        for j in k:t=qmul(t,x[j])
        ans=(ans[0]+t[0],ans[1]+t[1])
    return ans

def probabilities(g,xi):
    u=R(1,g['N']);return [u+x for x in xi]+[u-sum(xi,R(0))]

def centered(g,p):return [v-R(1,g['N']) for v in p[:-1]]

def test_gadget(g):
    d,m,N,r,delta,F,Q,a,b=[g[k] for k in ('d','m','N','r','delta','F','Q','a','b')]
    assert max(map(len,F))<=4
    assert l1(Q[0])<=delta/10
    assert all(l1(q)<=g['scales'][0]*r*r/(10*m) for q in Q[1:])
    for ai,bi,q in zip(a,b,Q):
        assert diff(F,ai)==add(mon((bi,bi)),mon((ai,)*3,-1),mon((ai,),-1))
        assert diff(F,bi)==add(mon((ai,bi),2),mon((bi,),-34),scale(q,2))
    for j in range(d):
        assert diff(F,j)==add(*(scale(mul(add(mon((bi,)),scale(q,-1)),diff(q,j)),2) for bi,q in zip(b,Q)))
    xi=[(p-R(1,N),v) for p,v in g['witness'][:-1]]
    assert sum(p for p,v in g['witness'])==1 and sum(v for p,v in g['witness'])==0
    assert all(qeval(q,xi)==(0,0) for q in Q)
    assert qeval(F,xi)==(0,0)
    assert all(qeval(diff(F,j),xi)==(0,0) for j in range(N-1))
    # All coordinates positive: |v|*sqrt(2) < 2|v|, exact rational certificate.
    assert all(p>2*abs(v) for p,v in g['witness'])
    # Check exact radial formula and inequalities on diverse rational simplex points.
    rng=random.Random(20261201)
    sample=[]
    for j in range(N):sample.append([R(int(i==j)) for i in range(N)])
    for _ in range(60):
        w=[rng.randrange(0,50) for _ in range(N)];s=sum(w)
        if s:sample.append([R(v,s) for v in w])
    for j in [0,d-1,a[0],b[-1]]:
        for sign in (-1,1):
            x=[R(0)]*(N-1);x[j]=sign*delta;sample.append(probabilities(g,x))
    # Samples just outside the scaled radial target and with only gate motion.
    for _ in range(40):
        x=[delta*R(rng.randrange(-10,11),20) for i in range(N-1)]
        sample.append(probabilities(g,x))
    certs=0;both_cases=[0,0]
    for p in sample:
        assert sum(p)==1 and min(p)>=0
        x=centered(g,p);rho2=sum(v*v for v in x[:d]);norm2=sum(v*v for v in x)
        D=-evalp(euler(F),x);sumD=R(0)
        assert evalp(F,x)<=0
        for i,(ai,bi,q) in enumerate(zip(a,b,Q)):
            av,bv=x[ai],x[bi];v=evalp(q,x);ev=evalp(euler(q),x)
            Di=av**4+av**2+(32-3*av)*bv*bv+2*(bv-v)*(bv-ev);sumD+=Di
            assert Di>=av*av+15*bv*bv-5*l1(q)**2
            if i==0 and rho2>=4*r*r: assert Di>=av*av+15*bv*bv+27*g['scales'][0]**2*r**4
        assert D==sumD
        if norm2>=delta*delta:
            assert D>0;certs+=1;both_cases[int(rho2<4*r*r)]+=1
    assert all(both_cases)
    return {'actions':N,'potential_terms':len(F),'rational_sample_points':len(sample),
            'strict_inward_checks':certs,'large_x_and_small_x_cases':both_cases,
            'gradient_identities':True,'Qsqrt2_equilibrium':True}


def test_lift(g,X,Y,marked=None):
    assert sum(v*v for v in X)==1
    assert all(evalp(q,X)==0 for q in g['L'])
    assert X[0]>0 and [X[i+1]/X[0] for i in range(g['n'])]==Y
    xi=[g['r']*v for v in X]+[R(0)]*(2*(g['m']+1))
    assert all(evalp(q,xi)==0 for q in g['Q'])
    assert evalp(g['F'],xi)==0
    assert all(evalp(diff(g['F'],i),xi)==0 for i in range(g['N']-1))
    p=probabilities(g,xi)
    assert min(p)>0 and sum(p)==1
    if marked is not None: assert [xi[i]/g['r'] for i in g['marks']]==marked
    return p


def test_tensor(g,p_eq):
    N=g['N'];A=materialize(g['F'],N,g['eta'],g['B'])
    assert len(A)==(N+3)*(N+2)*(N+1)*N//24
    assert all(R(1,2)-g['eta']<=v<=R(1,2)+g['eta'] for v in A.values())
    rng=random.Random(8872)
    for k in list(A)[:6]+[tuple(sorted(rng.randrange(N) for _ in range(4))) for _ in range(24)]:
        assert A[k]==payoff_oracle(g['F'],N,g['eta'],g['B'],k)
    samples=[p_eq,[R(1,N)]*N,[R(i+1,N*(N+1)//2) for i in range(N)]]
    for p in samples:
        # From the actual materialized tensor, compute H(p) and 1/4 of its gradient.
        H=R(0);dev=[R(0)]*N
        for k,v in A.items():
            c=v*multinomial(k);H+=c*prod(p[i] for i in k)
            for i,count in Counter(k).items():
                t=list(k);t.remove(i);dev[i]+=c*count*prod(p[j] for j in t)/4
        x=centered(g,p)
        assert H==R(1,2)+g['eta']*evalp(g['F'],x)/g['B']
        assert sum(pi*di for pi,di in zip(p,dev))==H
        for j in range(N-1):
            assert 4*(dev[j]-dev[-1])==g['eta']*evalp(diff(g['F'],j),x)/g['B']
        if p==p_eq:assert H==R(1,2) and all(di==H for di in dev)
    return {'multiset_entries':len(A),'pure_payoff_oracle_comparisons':30,'diagonal_and_deviation_tests':3,
            'rational_witness_is_equilibrium_from_explicit_tensor':True}


def main():
    here=Path(__file__).parent;out={}
    yes={'nvars':1,'quadratics':[[[1,[1]]]],'epsilon':'1/2','eta':'1/8'}
    no={'nvars':1,'quadratics':[[[1,[2]],[-2,[0]]]],'epsilon':'1/2','eta':'1/8'}
    marked={'nvars':1,'quadratics':[[[4,[1]],[-1,[0]]]],'marker_count':1,'epsilon':'1/2','eta':'1/8'}
    examples={'linear_yes':yes,'square_root_no':no,'marked_yes':marked}
    games={k:compile_game(v) for k,v in examples.items()}
    for k,g in games.items():
        out[k]=test_gadget(g)
        (here/(k+'.json')).write_text(json.dumps(examples[k],indent=2)+'\n')
        (here/(k+'_compiled.json')).write_text(json.dumps(serialize(g),indent=2)+'\n')
    # t=1/4, h=0, w=(1/2,0,0,0), z=1/2, c=(1/2,1/4,1/4,1/4)
    X=list(map(R,['1/4','0','1/2','0','0','0','1/2','1/2','1/4','1/4','1/4']))
    p=test_lift(games['linear_yes'],X,[R(0)])
    out['linear_yes']['explicit_rational_witness']=list(map(str,p))
    # Mark y=1/4: h=1/16, w^2=63/256, c^2=3/8.
    X=list(map(R,['1/4','1/16','7/16','3/16','2/16','1/16','1/2','1/2','1/4','1/4','0','1/4']))
    p2=test_lift(games['marked_yes'],X,[R(1,4)],[R(1,4)])
    out['marked_yes']['explicit_rational_witness']=list(map(str,p2))
    out['tensor_tests']=test_tensor(games['linear_yes'],p)
    A=materialize(games['linear_yes']['F'],games['linear_yes']['N'],games['linear_yes']['eta'],games['linear_yes']['B'])
    (here/'linear_yes_tensor.json').write_text(json.dumps({'actions':games['linear_yes']['N'],'players':4,
        'multisets':[[list(k),str(v)] for k,v in A.items()]},separators=(',',':'))+'\n')
    out['scope']='Exact finite identity/inequality and tensor tests only. No undecidability decision, general proof check, or upstream theorem verification.'
    (here/'verification.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='scope'},indent=2))

if __name__=='__main__': main()
