"""Exact certificate checks, not a general rational-feasibility solver."""
from compiler import *
import sympy as sp
import random
from pathlib import Path

ROOT=Path(__file__).resolve().parent

def eq0(x): return sp.simplify(x)==0

def verify_lift(g,X, rational=True):
    assert eq0(sum(v*v for v in X)-1)
    assert all(eq0(ev(l,X)) for l in g['L'])
    xi=affine_lift(g,X)
    assert eq0(ev(g['W'],xi))
    assert all(eq0(ev(deriv(g['W'],i),xi)) for i in range(g['N']-1))
    p=simplex_lift(g,X)
    assert eq0(sum(p)-1) and all(v>0 for v in p)
    assert all(abs(g['N']*v-1)<g['epsilon'] for v in p)
    return p

# Check the polynomial identity for the arbitrary residual Q and its Euler derivative E.
a,b,q,e=sp.symbols('a b q e')
W=-a*a/2-a**4/4+(a-16)*b*b-(b-q)**2
assert sp.expand(sp.diff(W,a)-(b*b-a**3-a))==0
assert sp.expand(sp.diff(W,b)-(2*(a-17)*b+2*q))==0
D=-a*sp.diff(W,a)-b*sp.diff(W,b)-e*sp.diff(W,q)
assert sp.expand(D-(a**4+a*a+(32-3*a)*b*b+2*(b-q)*(b-e)))==0
assert Q(4)-Q(121,144)>3
print('Symbolic gate derivatives and radial identity: PASS')

examples={
 'linear_yes': {'n':1,'equations':[[['1',[0]],['-1',[]]]]},
 'sqrt2_no': {'n':1,'equations':[[['1',[0,0]],['-2',[]]]]},
 'real_no': {'n':1,'equations':[[['1',[0,0]],['1',[]]]]},
}
rng=random.Random(20261201)
(ROOT/'examples').mkdir(exist_ok=True)
for name,data in examples.items():
    (ROOT/'examples'/f'{name}.json').write_text(json.dumps(data,indent=2)+'\n')
    for anchored in (True,False):
        g=compile_game(data,anchored); N=g['N']; m=g['m']; r=g['r']; delta=g['delta']; lam0=g['lam0']
        assert norm(g['qs'][0])<=delta/10
        assert all(norm(q)<=lam0*r*r/(10*m) for q in g['qs'][1:])
        assert 5*sum(norm(q)**2 for q in g['qs'])<delta*delta/10
        real=[sp.Rational(a.numerator,a.denominator)+sp.Rational(b.numerator,b.denominator)*sp.sqrt(2) for a,b in g['real']]
        rp=verify_lift(g,real,False); assert eq0(rp[0]-Q(1,N)-r/2)
        if anchored:
            p0=verify_lift(g,g['anchor']); assert p0[0]==Q(1,N)
        if name=='linear_yes':
            X=[Q(0)]*g['d']; X[0]=Q(1,2); X[1]=Q(1,4); X[g['h'][0]]=Q(1,4); X[g['z']]=Q(1,2)
            for i in g['w'][:3]+g['c'][:3]: X[i]=Q(1,4)
            p=verify_lift(g,X); assert p[0]==Q(1,N)+r/2
            assert X[g['h'][0]]/X[1]==1
        # Test inward estimates at rational simplex points, including vertices,
        # edge points, and points in the two distinct cases of Lemma 5.3.
        tests=[]
        for i in (0,g['d'],N-1):
            p=[Q(0)]*N;p[i]=Q(1);tests.append(p)
        for _ in range(8):
            weights=[rng.randrange(0,15) for _ in range(N)]; Wt=sum(weights)
            tests.append([Q(k,Wt) for k in weights])
        # Interior point whose x block is zero but gate block large.
        p=[Q(1,N)]*N; p[g['aidx'][0]]+=2*delta;p[-1]-=2*delta;tests.append(p)
        for p in tests:
            xi=[v-Q(1,N) for v in p[:-1]]
            if sum(v*v for v in xi)<delta**2: continue
            D=-sum(xi[i]*ev(deriv(g['W'],i),xi) for i in range(N-1))
            assert D>0
        # Polarization on a two-action face: full expectation over 16 profiles.
        u,v=0,N-1; prob=Q(2,5); p=[Q(0)]*N;p[u]=prob;p[v]=1-prob
        expectation=Q(0)
        from itertools import product
        for profile in product((u,v),repeat=4):
            val=payoff(g,profile)
            assert Q(1,2)-g['eta']<=val<=Q(1,2)+g['eta']
            assert val==payoff(g,tuple(reversed(profile)))
            expectation+=val*prod(p[i] for i in profile)
        assert expectation==Q(1,2)+g['eta']*ev(g['W'],[v-Q(1,N) for v in p[:-1]])/g['B']
        mode='anchored' if anchored else 'unanchored'
        if anchored:
            (ROOT/'examples'/f'{name}_compiled.json').write_text(json.dumps(to_json(g),indent=2)+'\n')
        print(f'{name}, {mode}, N={N}: coefficient bounds, exact lifts, sampled inward derivatives, polarization PASS')
print('Negative instances justified analytically (irrational sqrt(2), respectively no real solution), not by finite search.')
# Cubic boundary counterexample: the two strict negative outward derivatives
# have a positive midpoint derivative. This motivates critical-face filters.
x,y=sp.symbols('x y'); f=y*(x*(1-x)-sp.Rational(1,8)); gy=sp.diff(f,y)
assert gy.subs(x,sp.Rational(1,16))<0 and gy.subs(x,sp.Rational(15,16))<0 and gy.subs(x,sp.Rational(1,2))>0
print('Cubic boundary example: PASS')
print('All finite checks passed. No automated proof of the general theorems or the H10(Q) premise is claimed.')
