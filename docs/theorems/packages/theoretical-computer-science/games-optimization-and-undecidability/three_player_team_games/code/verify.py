#!/usr/bin/env python3
"""Finite exact checks, not a formal proof of the universal theorems."""
from fractions import Fraction as Q
from itertools import product as cartesian, permutations
import json, random
from pathlib import Path
from dataclasses import dataclass
from compiler import *

@dataclass(frozen=True)
class K:
    """Q(sqrt(2)), exact."""
    a:Q=Q(0); b:Q=Q(0)
    def __add__(self,o):
        if not isinstance(o,K): o=K(Q(o))
        return K(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return K(-self.a,-self.b)
    def __sub__(self,o): return self+-o
    def __rsub__(self,o): return -self+o
    def __mul__(self,o):
        if not isinstance(o,K): o=K(Q(o))
        return K(self.a*o.a+2*self.b*o.b,self.a*o.b+self.b*o.a)
    __rmul__=__mul__
    def __truediv__(self,o):return K(self.a/Q(o),self.b/Q(o))
    def __eq__(self,o):
        if not isinstance(o,K): o=K(Q(o))
        return self.a==o.a and self.b==o.b


def check_witness(g,coords):
    F=decode(g['potential']); assert value(F,coords)==0
    for j in range(len(coords)): assert value(deriv(F,j),coords)==0
    probs=probabilities(g,coords); assert sum(probs,Q(0))==1
    assert affine(g,probs)==coords
    return probs


def check_polarization(g):
    rng=random.Random(721);F=decode(g['potential']);B=Q(g['B']);eta=Q(g['eta']);N=g['N']
    ids=[0,g['v']-1,g['v'],N-1]
    ps=[Q(1,10),Q(2,10),Q(3,10),Q(4,10)]
    p=[Q(0)]*N
    for i,w in zip(ids,ps):p[i]=w
    z=affine(g,p)
    cache={}
    def A(i,j,k):
        t=tuple(sorted((i,j,k)))
        if t not in cache:cache[t]=payoff(g,t)
        return cache[t]
    diag=sum((p[i]*p[j]*p[k]*A(i,j,k) for i,j,k in cartesian(ids,repeat=3)),Q(0))
    assert diag==Q(1,2)+eta/B*value(F,z)
    for i in [0,g['v'],N-1,rng.randrange(N)]:
        e=[Q(0)]*N;e[i]=Q(1);w=affine(g,e)
        dev=sum((p[j]*p[k]*A(i,j,k) for j,k in cartesian(ids,repeat=2)),Q(0))
        assert 3*(dev-diag)==eta/B*sum((value(deriv(F,j),z)*(w[j]-z[j]) for j in range(N-1)),Q(0))
    for _ in range(8):
        profile=tuple(rng.randrange(N) for _ in range(3));a=payoff(g,profile)
        assert Q(1,2)-eta<=a<=Q(1,2)+eta
        assert all(payoff(g,pp)==a for pp in permutations(profile))
    return len(cache)


def check_bounds(g):
    F=decode(g['potential']); N=g['N'];m=g['m'];d=g['d'];sigma=Q(g['sigma']);gamma=Q(g['gamma']);M=Q(g['M0'])
    Qs=[decode(p) for p in g['scaled_residuals']]
    assert all(norm1(q)<=gamma/(4*m) for q in Qs)
    assert 2*M*sigma*sigma>27*m
    assert Q(g['v'],N)<=Q(g['epsilon'])/8
    assert sigma/g['k']+4*g['k']*gamma<=Q(g['epsilon'])/(8*N)
    # Check actual gate gradients as symbolic polynomials, including radial term.
    for i,q in enumerate(Qs):
        a=d+1+3*i;u=a+1;b=a+2
        assert deriv(F,a)==add(mono(2,u,a),mono(-1,a),mono(1,b,b))
        assert deriv(F,u)==add(mono(-2,u),mono(1,a,a))
        assert deriv(F,b)==add(mono(2,a,b),mono(-8,b),q)
    # Exact higher-welfare point: use radial residual and a very small b.
    coords=[Q(0)]*(N-1); q0=value(Qs[0],coords); assert q0<0
    coords[d+3]=-min(abs(q0)/8,Q(1,16*N))
    p=probabilities(g,coords); assert min(p)>0 and value(F,coords)>0
    # Check inward mass/gate radial estimates on exact rational sampled points.
    rng=random.Random(19); cases=0
    for _ in range(20):
        mass=[Q(rng.randrange(0,6)) for _ in range(N)]
        p=[j/sum(mass) for j in mass]; z=affine(g,p)
        E=-sum((value(deriv(F,j),z)*z[j] for j in range(N-1)),Q(0))
        if abs(z[0])>=sigma:assert E>0;cases+=1
        dg=-sum((value(deriv(F,j),z)*z[j] for j in range(d+1,N-1)),Q(0))
        if sum(j*j for j in z[d+1:])>=gamma*gamma:assert dg>0;cases+=1
    return cases


def main():
    here=Path(__file__).resolve().parent
    inputs={
       'linear_yes':{'nvars':1,'quadratics':[[[1,[1]],[-1,[0]]]],'epsilon':'1','eta':'1/4'},
       'square_root_no':{'nvars':1,'quadratics':[[[1,[2]],[-2,[0]]]],'epsilon':'1','eta':'1/4'},
       'marked_yes':{'nvars':1,'quadratics':[[[4,[1]],[-1,[0]]]],'marker_count':1,'epsilon':'1','eta':'1/8'},
    }
    out={}
    for name,inp in inputs.items():
        g=compile_game(inp);d=g['d'];N=g['N'];r=Q(g['r0']);idx=g['compact_coordinate_indices']
        (here/(name+'.json')).write_text(json.dumps(inp,indent=2)+'\n');(here/(name+'_compiled.json')).write_text(json.dumps(g,indent=2)+'\n')
        X=[K() for _ in range(N-1)];X[idx['z']]=K(Q(0),r/2);X[idx['c'][0]]=K(Q(0),r/2)
        pp=check_witness(g,X); assert pp[idx['z']-1].b!=0
        # Establish positivity of Q(sqrt(2)) witness with elementary abs bound sqrt(2)<2.
        assert all(j.a>2*abs(j.b) for j in pp)
        # Two yes examples, using four-square witnesses with rational coordinates.
        if name!='square_root_no':
            X=[Q(0)]*(N-1)
            if name=='linear_yes':
                t=Q(1,4);H=Q(1,4);z=Q(1,2);w=[Q(1,4)]*3+[Q(0)];c=[Q(1,2),Q(1,4),Q(1,4),Q(1,4)]
            else:
                # t=1/4, H=1/16, M=1/4. w^2=63/256=49+9+4+1; c^2=6/16.
                t=Q(1,4);H=Q(1,16);z=Q(1,2);w=[Q(i,16) for i in (7,3,2,1)];c=[Q(i,4) for i in (2,1,1,0)]
                X[idx['marks'][0]]=r*Q(1,4)
            X[idx['t']]=r*t;X[idx['H'][0]]=r*H;X[idx['z']]=r*z
            for j,wj in zip(idx['w'],w):X[j]=r*wj
            for j,cj in zip(idx['c'],c):X[j]=r*cj
            p=check_witness(g,X);assert min(p)>0 and max(abs(N*j-1) for j in p)<Q(g['epsilon'])
            assert X[idx['H'][0]]/X[idx['t']]==(Q(1) if name=='linear_yes' else Q(1,4))
            (here/(name+'_rational_equilibrium.json')).write_text(json.dumps([str(j) for j in p],indent=2)+'\n')
        cases=check_bounds(g);tensor=check_polarization(g)
        out[name]={'N':N,'gates':g['m'],'exact_quadratic_field_witness':'passed','rational_witness':'passed' if name!='square_root_no' else 'not applicable (x^2=2 is insoluble over Q)','symbolic_gate_gradients':'passed','scale_certificates':'passed','higher_welfare_rational_profile':'passed','inward_direction_sample_cases':cases,'distinct_sample_tensor_entries':tensor,'polarization_and_deviation_identity':'passed'}
    result={'status':'passed','scope':'Exact finite examples and identities; no upstream verification, no Lean, and no general decidability test.', 'examples':out}
    (here/'verification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))

if __name__=='__main__':main()
