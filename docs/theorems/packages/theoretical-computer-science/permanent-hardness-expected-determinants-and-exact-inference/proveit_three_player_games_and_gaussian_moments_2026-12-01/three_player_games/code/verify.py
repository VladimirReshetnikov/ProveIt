#!/usr/bin/env python3
"""Exact checks of the delivered compiler and concrete games.

This is a consistency check, not a proof of the general theorem or of H10(Q).
Requires only the Python standard library. The separate symbolic gate audit
uses SymPy. Run this file from any working directory.
"""
from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path

from compiler import (add, compile_problem, derivative, evaluate, mul, power,
                      read_problem, write_json)


class Quadratic:
    """Exact a+b*sqrt(2)."""
    __slots__ = ('a','b')
    def __init__(self,a=0,b=0):
        if isinstance(a,Quadratic):
            self.a,self.b = a.a,a.b
        else:
            self.a,self.b = F(a),F(b)
    @staticmethod
    def cast(value):
        return value if isinstance(value,Quadratic) else Quadratic(value)
    def __add__(self,other):
        other=self.cast(other)
        return Quadratic(self.a+other.a,self.b+other.b)
    __radd__=__add__
    def __neg__(self):
        return Quadratic(-self.a,-self.b)
    def __sub__(self,other):
        return self+-self.cast(other)
    def __rsub__(self,other):
        return self.cast(other)+-self
    def __mul__(self,other):
        other=self.cast(other)
        return Quadratic(self.a*other.a+2*self.b*other.b,
                         self.a*other.b+self.b*other.a)
    __rmul__=__mul__
    def __truediv__(self,other):
        other=self.cast(other)
        d=other.a**2-2*other.b**2
        if not d: raise ZeroDivisionError
        return self*Quadratic(other.a/d,-other.b/d)
    def __pow__(self,n):
        out=Quadratic(1)
        for _ in range(n): out=out*self
        return out
    def __eq__(self,other):
        other=self.cast(other)
        return self.a==other.a and self.b==other.b
    def json(self):
        return [str(self.a),str(self.b)]


ROOT=Path(__file__).resolve().parents[1]
COUNTS={}


def record(name,count):
    COUNTS[name]=COUNTS.get(name,0)+count


def direct_F(p,artifact,internals):
    k=artifact['pair_count']
    masses=[p[2*j]+p[2*j+1] for j in range(k)]
    z=[p[2*j]-p[2*j+1] for j in range(k)]
    return evaluate(internals['G'],z)-20*k*sum((v-F(1,k))**2 for v in masses)


def direct_H(v,artifact,internals):
    total=sum(v)
    if not total:
        assert all(x==0 for x in v)
        return F(0)
    return total**3*direct_F([x/total for x in v],artifact,internals)


def add_vectors(*vs):
    return [sum(xs) for xs in zip(*vs)]


def basis(N,i):
    return [F(j==i) for j in range(N)]


def independent_polarization(triple,artifact,internals):
    N=artifact['actions']
    u,v,w=[basis(N,i) for i in triple]
    return (direct_H(add_vectors(u,v,w),artifact,internals)
            -direct_H(add_vectors(u,v),artifact,internals)
            -direct_H(add_vectors(u,w),artifact,internals)
            -direct_H(add_vectors(v,w),artifact,internals)
            +direct_H(u,artifact,internals)+direct_H(v,artifact,internals)
            +direct_H(w,artifact,internals))/6


def verify_instance(filename,full_tensor=False):
    data=json.loads((ROOT/'examples'/filename).read_text())
    artifact,tensor,internals=compile_problem(data,materialize_tensor=full_tensor)
    N=artifact['actions']; k=artifact['pair_count']; d=artifact['compact_dimension']
    radius=internals['radius']; eta=F(artifact['eta'])
    assert N==2*(data['nvars']+3*len(data['quadratics'])+19)
    assert max(map(len,internals['H']))==3
    assert all(len(m)==3 for m in internals['H'])
    assert all(sum(abs(c) for c in q.values())<=F(1,64*k) for q in internals['Q'])
    record('residual_coefficient_bounds',len(internals['Q']))

    # Exact universal real witness, including every residual and derivative.
    n=data['nvars']; zeta=n+5; v1=n+6
    X=[Quadratic(0) for _ in range(d)]
    X[zeta]=X[v1]=Quadratic(0,F(1,2))
    assert sum(x*x for x in X)==1
    assert all(evaluate(p,X)==0 for p in internals['residuals'])
    z=[radius*x for x in X]+[Quadratic(0) for _ in range(k-d)]
    assert all(evaluate(q,z[:d])==0 for q in internals['Q'])
    assert all(evaluate(derivative(internals['G'],j),z)==0 for j in range(k))
    p=[]
    for v in z: p.extend([(Quadratic(F(1,k))+v)/2,(Quadratic(F(1,k))-v)/2])
    assert sum(p)==1
    assert direct_F(p,artifact,internals)==0
    assert radius<F(1,k)
    record('exact_real_witness_gradient_coordinates',k)

    # Independently polarize F, rather than reuse coefficient extraction.
    triples=[(0,0,0),(0,0,1),(0,1,2),(N-1,N-1,N-1),
             (2*d,2*d+2,2*d+4),(1,N-2,N-1)]
    triples += [tuple(sorted(((7*j)%N,(11*j+3)%N,(13*j+5)%N))) for j in range(20)]
    lookup={tuple(t):F(c) for t,c in tensor} if tensor else None
    for tri in triples:
        coeff=internals['H'].get(tri,F(0))
        orbit=math.factorial(3)//math.prod(math.factorial(tri.count(v)) for v in set(tri))
        independent=independent_polarization(tri,artifact,internals)
        assert independent==coeff/orbit
        if lookup is not None:
            assert lookup[tri]==F(1,2)+internals['normalization']*independent
    record('independent_polarization_profiles',len(triples))

    # Compare homogeneous expansion against original potential off the simplex.
    for trial in range(4):
        values=[F((i*11+trial*7)%13) for i in range(N)]
        assert evaluate(internals['H'],values)==direct_H(values,artifact,internals)
    record('independent_homogenization_checks',4)

    stem=filename.removesuffix('.json')
    write_json(ROOT/'examples'/(stem+'_compiled.json'),artifact)
    if tensor is not None:
        assert len(tensor)==math.comb(N+2,3)
        assert all(F(1,2)-eta<=F(v)<=F(1,2)+eta for _,v in tensor)
        record('pure_payoff_interval_checks',len(tensor))
        write_json(ROOT/'examples'/(stem+'_tensor.json'),
                   {'actions':N,'players':3,'convention':artifact['tensor_convention'],'entries':tensor})
    return artifact,tensor,internals


def verify_rational_equilibrium(artifact,tensor,internals):
    d=artifact['compact_dimension']; k=artifact['pair_count']; N=artifact['actions']
    X=[F(0)]*d
    # t=h=w1=v1=1/2, so Y=h/t=1.
    for j in (0,1,2,7): X[j]=F(1,2)
    assert sum(x*x for x in X)==1
    assert all(evaluate(q,X)==0 for q in internals['residuals'])
    z=[internals['radius']*x for x in X]+[F(0)]*(k-d)
    p=[]
    for v in z: p.extend([(F(1,k)+v)/2,(F(1,k)-v)/2])
    assert sum(p)==1 and all(v>0 for v in p)
    assert max(abs(N*v-1) for v in p)<=F(artifact['epsilon'])/4
    assert all(evaluate(derivative(internals['G'],j),z)==0 for j in range(k))
    lookup={tuple(t):F(c) for t,c in tensor}
    payoffs=[]
    for i in range(N):
        value=F(0)
        for j in range(N):
            for l in range(j,N):
                value+=(1 if j==l else 2)*lookup[tuple(sorted((i,j,l)))]*p[j]*p[l]
        assert value==F(1,2)
        payoffs.append(str(value))
    record('positive_game_exact_pure_deviation_checks',N)
    common_denominator=math.lcm(*(x.denominator for x in p))
    write_json(ROOT/'examples'/'linear_yes_equilibrium.json',{
        'source_solution':['1'],'compact_point':[str(x) for x in X],
        'strategy':[str(x) for x in p], 'pure_deviation_payoffs':payoffs,
        'common_denominator':common_denominator,
        'all_probabilities_strictly_positive':True,
        'verification':'Exact fractions; all 46 pure deviations give payoff 1/2.'})


def verify_small_game():
    # Bernstein polynomial expansion from the four multiset entries.
    p={(0,):F(1)}; one_minus=add({():F(1)}, {(0,):F(-1)})
    entries=[F(0),F(1,3),F(2,3),F(1,3)]
    diagonal={}
    for j,u in enumerate(entries):
        term=mul(power(p,j),power(one_minus,3-j))
        diagonal=add(diagonal,{m:u*math.comb(3,j)*c for m,c in term.items()})
    assert diagonal=={(0,):F(1),(0,0,0):F(-2,3)}
    assert derivative(diagonal,0)=={():F(1),(0,0):F(-2)}
    assert evaluate(derivative(diagonal,0),[Quadratic(0,F(1,2))])==0
    assert evaluate(derivative(diagonal,0),[F(0)])>0
    assert evaluate(derivative(diagonal,0),[F(1)])<0
    record('two_action_irrational_example',1)


def main():
    pos=verify_instance('linear_yes.json',full_tensor=True)
    verify_rational_equilibrium(*pos)
    verify_instance('square_root_no.json')
    verify_instance('large_witness.json')
    verify_small_game()
    report={'status':'PASS','arithmetic':'fractions.Fraction and exact Q(sqrt(2))',
            'checks':COUNTS,
            'limitations':['Finite consistency checks do not prove the general theorem.',
                'The absence of rational solutions for Y^2=2 is a mathematical fact, not established by search.',
                'No universal arithmetic theorem or proof assistant build is verified by this script.']}
    write_json(ROOT/'verification'/'compiler_checks.json',report)
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
