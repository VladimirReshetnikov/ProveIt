#!/usr/bin/env python3
"""Exact arithmetic checks of the local compiler and stream rules.

The imported universal single-fold polynomial is not supplied by its source.
These are decidable illustrative examples, not a test of the universal theorem.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import comb, isqrt
from pathlib import Path
import json
import random
import sympy as sp


@dataclass
class Compiled:
    e: sp.Symbol
    j: sp.Symbol
    s: sp.Symbol
    b: sp.Symbol
    witnesses: tuple
    gates: list
    residuals: list

    @property
    def occupations(self):
        return (self.j, self.s, self.b, *self.witnesses, *(z for z, _ in self.gates))

    def evaluator(self):
        f = sp.lambdify((self.e, *self.occupations), self.residuals, 'math')
        def evaluate(e, x):
            q = sum(int(v)**2 for v in f(e, *x))
            return q, x[0] + (1 + sum(x[1:])) * q
        return evaluate

    def canonical(self, e, j, s, b, *w):
        assert len(w) == len(self.witnesses)
        vals = dict(zip((self.e, self.j, self.s, self.b, *self.witnesses), (e, j, s, b, *w)))
        for z, rhs in self.gates:
            vals[z] = int(rhs.subs(vals))
        return tuple(vals[v] for v in self.occupations)

    def check_symbolic(self):
        syms = (self.e, *self.occupations)
        vac = dict.fromkeys(self.occupations, 0)
        for r in self.residuals:
            assert sp.Poly(r, *syms).total_degree() <= 2
            assert len(r.free_symbols - {self.e}) <= 3
            assert r.subs(vac) == 0
            for y in self.occupations[1:]:
                assert len((y*r**2).free_symbols - {self.e}) <= 4
                # The degree bound follows without expanding the full H.
                assert sp.Poly(y*r**2, *syms).total_degree() <= 5
        return len(self.occupations), len(self.residuals)

    def as_json(self):
        return dict(parameter=str(self.e), occupation_variables=list(map(str,self.occupations)),
                    gate_definitions=[dict(output=str(z), rhs=str(r)) for z,r in self.gates],
                    residuals=list(map(str,self.residuals)),
                    energy='j + (1 + sum(all occupation variables except j)) * sum(residual**2)')


def compile_poly(P, e, j, b, witnesses=()):
    """Compile an integer polynomial P(e,j,b,w) to a local quintic energy.

    The caller must supply the single-fold promise and no solutions at j=0,1
    to obtain the exact spectral conclusions of the paper. The compiler itself
    is an unconditional algebraic transformation; it does not test promises.
    """
    s = sp.Symbol('s')
    variables = (e, j, b, *witnesses)
    gates, res = [], [s*(s-1), (1-s)*b, *((1-s)*w for w in witnesses)]

    def gate(rhs):
        z = sp.Symbol(f'g{len(gates)+1}')
        assert z not in variables and z != s
        rhs = sp.sympify(rhs)
        gates.append((z, rhs))
        res.append(z-rhs)
        return z

    accum = {1:sp.Integer(0), -1:sp.Integer(0)}
    for powers, c in sp.Poly(P, *variables, domain=sp.ZZ).terms():
        if c == 0:
            continue
        z = s
        for v, p in zip(variables, powers):
            for _ in range(p):
                z = gate(z*v)
        sign = 1 if c>0 else -1
        accum[sign] = gate(accum[sign]+abs(c)*z)
    res.append(accum[1]-accum[-1])
    return Compiled(e,j,s,b,tuple(witnesses),gates,list(map(sp.sympify,res)))


def tuples_at_most(D, B):
    if D == 0:
        yield ()
    elif D == 1:
        for x in range(B+1):
            yield (x,)
    else:
        for x in range(B+1):
            for y in tuples_at_most(D-1,B-x):
                yield (x,*y)


def invalid_counts(c, e, N):
    f, D = c.evaluator(), len(c.occupations)
    out = [0]*(N+1)
    tested = 0
    for x in tuples_at_most(D,N):
        tested += 1
        Q,h = f(e,x)
        if Q:
            assert h >= 1+sum(x)
            if h<=N:
                out[h]+=1
    assert tested == comb(N+D,D)
    assert out[0]==out[1]==0
    return out,tested


def ceil_fraction(q):
    return -(-q.numerator//q.denominator)


def sparse(n,q):
    if n<2 or q is None: return 0
    q=Fraction(q)
    assert q>=0
    return 1<<min(n*n,ceil_fraction(q*n))


def dense(n,q):
    if n<2: return 0
    q=Fraction(q)
    assert q>=0
    u,v=q.numerator,q.denominator
    rhs=1<<(u*n)
    lo,hi=0,1<<(n*n)
    while lo<hi:
        m=(lo+hi+1)//2
        if (m*n*n)**v<=rhs: lo=m
        else: hi=m-1
    return lo


def threshold_events(qs,a,max_k,max_v):
    """Finite toy test of (8): true upper-cut witnesses occur at u=i+3.

    R(i,u,v) is recursive. For q_i<=a all u eventually refuted; for
    q_i>a, u=i+3 never refuted. Late refutations intentionally permit
    some spurious events at small k.
    """
    def R(i,u,v):
        return (qs[i]>a and u==i+3) or v < (i+2*u)%7
    out=[]
    for k in range(max_k+1):
        for j in range(k+1):
            if all(any(not R(i,u,v) for v in range(max_v+1))
                   for i in range(k+1) if qs[i]<=qs[j]
                   for u in range(k+1)):
                out.append((j,k))
    return out


def main():
    out={}
    e,j,b,w=sp.symbols('e j b w')
    P=j-2-(b+e)**2-w
    C=compile_poly(P,e,j,b,(w,))
    D,nr=C.check_symbolic()
    F=C.evaluator()
    canonical_count=0
    valid_by_level={}
    for ev in range(3):
        valid_by_level[str(ev)]={}
        for jv in range(10):
            expected=max(0,isqrt(jv-2)-ev+1) if jv>=2 else 0
            active=[]
            for sv,bv,wv in product(range(3),range(5),range(9)):
                x=C.canonical(ev,jv,sv,bv,wv)
                q,h=F(ev,x)
                canonical_count+=1
                valid=(sv==0 and bv==wv==0) or (sv==1 and jv-2-(bv+ev)**2-wv==0)
                assert (q==0)==valid
                if q:
                    assert h>=1+sum(x)
                else:
                    assert h==jv
                if valid and sv==1:
                    active.append(x)
                    for i in range(4,D):
                        bad=list(x);bad[i]+=1
                        assert F(ev,bad)[0]>0
            assert len(active)==expected
            valid_by_level[str(ev)][str(jv)]=len(active)
    out['quadratic_example']={'polynomial':str(P),'modes':D,'residuals':nr,
        'canonical_assignments_checked':canonical_count,'active_counts':valid_by_level}
    rng=random.Random(1234)
    random_count=1000
    for _ in range(random_count):
        ev=rng.randrange(5)
        x=tuple(rng.randrange(4) for _ in range(D))
        q,h=F(ev,x)
        assert q>=0 and h>=0
        if q: assert h>=sum(x)+1
        if h<2: assert x in ((0,)*D,(1,)+(0,)*(D-1))
    out['random_invalid_checks']=random_count
    inv, tested=invalid_counts(C,0,4)
    out['quadratic_example']['invalid_counts_through_energy_4']=inv
    out['quadratic_example']['finite_box_tuples']=tested

    # Tiny independently exhaustive sublevel extraction. This example has no
    # witness coordinates: P=j-2-b, one active solution for each j>=2.
    # The witness-free example tests the compiler, not the imported theorem.
    T=compile_poly(j-2-b,e,j,b)
    dt,rt=T.check_symbolic()
    ft=T.evaluator()
    invalid,tiny_tested=invalid_counts(T,0,2)
    active=T.canonical(0,2,1,0)
    expected={T.canonical(0,n,0,0) for n in range(3)}|{active}
    for x in tuples_at_most(dt,2):
        q,h=ft(0,x)
        if q and h<=2: expected.add(x)
    limit=sum(active)
    actual=set(); searched=0
    for x in tuples_at_most(dt,limit):
        searched+=1
        if ft(0,x)[1]<=2: actual.add(x)
    assert actual==expected
    assert len(actual)==4+sum(invalid)
    out['tiny_example']={'modes':dt,'residuals':rt,'energy_bound':2,
        'complete_basis_count':len(actual),'active_occupation_sum':limit,
        'occupation_tuples_exhaustively_checked':searched,'invalid_counts':invalid}

    # Dense and sparse integer comparisons. No floating point is used.
    count=0
    for n in range(2,19):
        for q in (Fraction(0),Fraction(1,3),Fraction(1),Fraction(7,5),Fraction(3),Fraction(25)):
            d=dense(n,q); u,v=q.numerator,q.denominator
            cap=1<<(n*n); rhs=1<<(u*n)
            assert (d*n*n)**v<=rhs
            if d<cap: assert ((d+1)*n*n)**v>rhs
            k=sparse(n,q)
            assert k==1<<min(n*n,ceil_fraction(q*n))
            if n>=q+1: assert k**v>=rhs
            count+=1
    out['exact_stream_count_comparisons']=count

    # Event synchronization: example with true cut a=7/5.
    a=Fraction(7,5)
    qs=[Fraction(0),Fraction(1),Fraction(3,2),Fraction(2),Fraction(3),Fraction(1,2)]
    qs.extend(Fraction(i%8,1+i%3) for i in range(6,25))
    events=threshold_events(qs,a,24,6)
    for k in range(25):
        for jx in range(k+1):
            if qs[jx]<=a: assert (jx,k) in events
    # q_2=3/2 is a fixed failing smaller threshold. Its witness u=5.
    assert all(k<5 for jx,k in events if qs[jx]>=Fraction(3,2))
    out['event_synchronization']={'candidate_pairs':sum(range(1,26)),
        'successful_pairs':len(events),'spurious_high_pairs':sum(qs[jx]>=Fraction(3,2) for jx,k in events)}

    # Endpoint rounding on both a dyadic and a non-dyadic rational limit.
    endpoint=[]
    for a in (Fraction(3,2),Fraction(7,5)):
        for k in range(1,8):
            seq=[Fraction(ceil_fraction(max(Fraction(0),a-Fraction(1,s+1))*(1<<k)),1<<k)
                 for s in range(k,2001)]
            assert all(x<=y for x,y in zip(seq,seq[1:]))
            assert seq[-1]==Fraction(ceil_fraction(a*(1<<k)),1<<k)
            assert a<=seq[-1]<=a+Fraction(1,1<<k)
            n=20+k
            d=sparse(n,seq[-1]); assert d**a.denominator>=1<<(a.numerator*n)
            # dense from below: d*n^2 <= 2^(a*n), certified exactly
            q=max(Fraction(0),a-Fraction(1,n+1)); d=dense(n,q)
            assert (d*n*n)**a.denominator<=1<<(a.numerator*n)
            endpoint.append({'a':str(a),'k':k,'last_grid_value':str(seq[-1])})
    out['endpoint_examples']=endpoint
    out['status']='PASS: finite exact algebraic and arithmetic checks only'
    out['sympy_version']=sp.__version__
    dest=Path(__file__).resolve().parent
    (dest/'example_compiled.json').write_text(json.dumps(C.as_json(),indent=2)+'\n')
    (dest/'verification.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ('endpoint_examples',)},indent=2))

if __name__=='__main__': main()
