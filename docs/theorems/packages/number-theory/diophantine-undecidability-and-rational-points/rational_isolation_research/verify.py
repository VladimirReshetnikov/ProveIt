#!/usr/bin/env python3
"""Finite exact checks; the proofs in paper.tex establish the general claims."""
from __future__ import annotations
import json
from pathlib import Path
import sympy as sp
from compiler import (build_octic,compact_chart,export,from_sparse,select_scale,
                      smoothness_test,sq,stereo)
ROOT=Path(__file__).resolve().parent


def load(name,direct=False):
    obj=json.loads((ROOT/name).read_text())
    src=sp.symbols(f'a0:{obj["nvars"]}')
    qs=[from_sparse(q,src) for q in obj['quadratics']]
    lam=sp.Rational(obj.get('lambda','1'))
    chart,gs=(src,qs) if direct else compact_chart(qs,src,lam)
    return build_octic(gs,chart,sp.Rational(obj['epsilon'])),lam


def point(a):
    return (*stereo(tuple(map(sp.Rational,a))),*(sp.Integer(0),)*6)


def check_point(data, M, q):
    sub=dict(zip(data['X'],q))
    P=data['P'].subs(sub,simultaneous=True)
    R=data['R'].subs(sub,simultaneous=True)
    assert R==1 and P==0 and 2*M*M*(R**4-1)-P**2==0
    assert all(g.subs(sub,simultaneous=True)==0 for g in data['residuals'])


def pole(data):
    return tuple(sp.Integer(str(x)=='z') for x in data['X'])


def check_scale(data,M):
    delta=sp.Rational(len(data['X']))*data['C0']**2/M**2
    assert delta <= data['eps']/100000
    return str(delta)


def main():
    R,P,M=sp.symbols('R P M', nonzero=True)
    identity=sp.cancel(((R-1)/(R+1))**3+(R-1)/(R+1)-(P/(M*(R+1)**2))**2
                       -(2*M*M*(R**4-1)-P**2)/(M*M*(R+1)**4))
    assert identity==0
    report={'symbolic_gate_identity':True, 'direct_chart_examples':[], 'compact_example':{}}
    for name, examples in [('example_finite_chart.json',[0,1]),('example_unbounded_chart.json',[0,1,10,100,1000])]:
        data,lam=load(name,direct=True)
        M,branches=select_scale(data)
        p=pole(data); check_point(data,M,p)
        distances=[]
        for a in examples:
            q=point([a]);check_point(data,M,q)
            dist2=sq([x-y for x,y in zip(p,q)])
            assert dist2==sp.Rational(4,1+a*a)
            distances.append({'a':a,'distance_squared':str(dist2)})
        if 'finite' in name:
            # The direct chart has exactly these two rational solutions.
            assert sp.solve(data['gs'][0],data['chart_vars'][0])==[0,1]
        report['direct_chart_examples'].append(dict(source=name, M=M,dimension=len(data['X']),
            branches=branches,scale_delta=check_scale(data,M),distances=distances))
    data,lam=load('example_compact.json')
    M,branches=select_scale(data,candidate_only=True)
    # Original a=2, h=1/2, t=1/4, x=1/2, u=0, ||v||^2=7/16.
    s=sp.Integer(2);t=sp.Rational(1,4);x=sp.Rational(1,2);h=sp.Rational(1,2)
    u=(sp.Integer(0),)*4
    v=tuple(map(sp.Rational,['1/2','1/4','1/4','1/4']))
    assert sq((t,x,*u,h,*v))==1
    a=(s,*(lam*w for w in (t,x,*u,h,*v)))
    sub=dict(zip(data['chart_vars'],a))
    assert all(g.subs(sub,simultaneous=True)==0 for g in data['gs'])
    p=pole(data);q=point(a)
    check_point(data,M,p);check_point(data,M,q)
    dist2=sq([x-y for x,y in zip(p,q)])
    assert dist2==4/(1+s*s+lam*lam)==sp.Rational(16,29)
    # Construct distinct rational lifts converging to the witness along its v sphere.
    tangent=(sp.Rational(1),sp.Rational(-2),sp.Integer(0),sp.Integer(0))
    assert sum(x*y for x,y in zip(v,tangent))==0
    perturbed=[]
    previous=None
    for n in [10,100,1000]:
        b=tuple(x+y/n for x,y in zip(tangent,v))
        dot=sum(x*y for x,y in zip(v,b))
        vnew=tuple(x-2*dot*y/sq(b) for x,y in zip(v,b))
        assert vnew!=v and sq(vnew)==sq(v)
        anew=(s,*(lam*w for w in (t,x,*u,h,*vnew)))
        qnew=point(anew);check_point(data,M,qnew)
        assert sq([x-y for x,y in zip(p,qnew)])==dist2
        d2=sq([x-y for x,y in zip(q,qnew)])
        assert d2>0 and (previous is None or d2<previous)
        previous=d2;perturbed.append(str(d2))
    report['compact_example']=dict(source='example_compact.json', M=M,dimension=len(data['X']),
        exact_chart_witness=[str(x) for x in a],pole=[str(x) for x in p],lift=[str(x) for x in q],
        distance_squared=str(dist2),nearby_same_fiber_distances_squared=perturbed,
        scale_delta=check_scale(data,M),complex_smoothness_certified=False,
        caveat='The full-dimensional compact example is an intermediate candidate; its Jacobian test was not run to completion. The two direct-chart examples were certified.')
    (ROOT/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
