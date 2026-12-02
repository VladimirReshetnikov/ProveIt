#!/usr/bin/env python3
"""Exact finite diagnostics. No proof of the imported single-fold theorem.
The sparse-polynomial compiler accepts a supplied polynomial and variable names.
The explicit toy polynomial has decidable fibers; it is not universal.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
import random
import json


def add(p, q):
    r = defaultdict(int, p)
    for m, c in q.items():
        r[m] += c
    return {m: c for m, c in r.items() if c}


def scale(p, c):
    return {m: c*v for m, v in p.items() if c*v}


def mul(p, q):
    r = defaultdict(int)
    for m, c in p.items():
        for n, d in q.items():
            r[tuple(sorted(m+n))] += c*d
    return {m: c for m, c in r.items() if c}


def var(x):
    return {(x,): 1}


def const(c):
    return {(): c} if c else {}


def sub(p, q):
    return add(p, scale(q, -1))


def sq(p):
    return mul(p,p)


class Compiler:
    """Compile P(a,j,u,w) to h=j+2(1+L)Q using quadratic residuals."""
    def __init__(self, p, data, witness):
        self.base = ('j','s') + tuple(data) + tuple(witness)
        assert len(set(self.base)) == len(self.base) and 'a' not in self.base
        self.data = tuple(data)
        self.witness = tuple(witness)
        self.coords = list(self.base)
        self.gates = []
        s = var('s')
        self.residuals = [mul(s, sub(s,const(1)))]
        self.residuals += [mul(sub(const(1),s),var(x)) for x in (*data,*witness)]
        am = self.gate('mul','s','a')
        jm = self.gate('mul','s','j')
        rename = {'a':am,'j':jm}
        terms = [[],[]]
        for mon, c in sorted(p.items()):
            if not c:
                continue
            xs = [rename.get(x,x) for x in mon]
            v = self.gate('const',abs(c))
            for x in xs:
                v = self.gate('mul',v,x)
            terms[c<0].append(v)
        outs = []
        for ts in terms:
            v = self.gate('const',0)
            for x in ts:
                v = self.gate('add',v,x)
            outs.append(v)
        self.residuals.append(sub(var(outs[0]),var(outs[1])))
        self.Q = {}
        for r in self.residuals:
            self.Q = add(self.Q,sq(r))
        L = const(1)
        for x in self.coords:
            L = add(L,var(x))
        self.h = add(var('j'),scale(mul(L,self.Q),2))
        assert max(map(len,self.h)) <= 5
        assert all(len(set().union(*(set(m) for m in r)) - {'a'}) <= 3
                   for r in self.residuals)

    def gate(self, op, x, y=None):
        v = f'g{len(self.gates)}'
        assert v not in self.coords
        self.coords.append(v)
        self.gates.append((v,op,x,y))
        rhs = (scale(var('s'),x) if op=='const' else
               add(var(x),var(y)) if op=='add' else mul(var(x),var(y)))
        self.residuals.append(sub(var(v),rhs))
        return v

    @staticmethod
    def evaluate(p, values):
        ans = 0
        for mon,c in p.items():
            for x in mon:
                c *= values[x]
            ans += c
        return ans

    def extend(self, a, j, s, data, witness):
        values = dict(zip(self.base,(j,s,*data,*witness)))
        values['a']=a
        for v,op,x,y in self.gates:
            values[v] = (x*s if op=='const' else
                         values[x]+values[y] if op=='add' else values[x]*values[y])
        return values

    def energy(self, v):
        q = sum(self.evaluate(r,v)**2 for r in self.residuals)
        L = sum(v[x] for x in self.coords)
        h = v['j']+2*(1+L)*q
        assert self.evaluate(self.Q,v)==q
        assert self.evaluate(self.h,v)==h
        if q:
            assert h>=2*(1+L)
        return h,q


def clock_checks():
    rng = random.Random(242)
    count = 0
    for k in range(1,7):
        B = 4**k
        for _ in range(30):
            stages = {i:rng.randrange(0,10) for i in range(10) if rng.randrange(2)}
            events = [(2*i,0) for i in range(10)]+[(2*i+1,s) for i,s in stages.items()]
            raw = F(0)
            for e,s in events:
                t = e*e+s
                j = t+2*(e+1)
                z = 2**t
                term = F(z**k,2**(k*j))
                assert term == F(1,B**(e+1))
                assert j>=2 and z<=2**j
                raw += term
                count += 1
            even = F(B,B*B-1)*(1-F(1,B**20))
            odd = sum((F(1,(B*B)**(i+1)) for i in stages), F(0))
            assert raw == even+odd
    return count


def digit_checks():
    cases = 0
    for b in (3,4,16,256):
        for bits in product((0,1),repeat=8):
            base = sum((F(x,b**(i+1)) for i,x in enumerate(bits)),F(0))
            tail_max = F(1,b**8*(b-1))
            # Test both extremal unresolved infinite tails, with exact worst-case noise.
            for tail in (F(0),tail_max):
                residual = base+tail
                for i,x in enumerate(bits):
                    u = F(1,b**(i+1))
                    threshold = (u+u/(b-1))/2
                    for err in (-u/8,u/8):
                        assert (residual+err > threshold)==bool(x)
                        cases+=1
                    residual-=x*u
    return cases


def excess_checks():
    rng=random.Random(17)
    cases=0
    for _ in range(100):
        r=F(0); prev=F(0); accum=F(0)
        for t in range(32):
            r=max(r,F(rng.randrange(0,1001),1000))
            b=F((r*2**t).__floor__(),2**t)
            z=2**(t+2)*(b-prev)
            assert z.denominator==1 and 0<=z<=2**(t+2)
            accum+=F(z,2**(t+2))
            assert accum==b and 0<=r-b<F(1,2**t)
            prev=b
            cases+=1
    return cases


def compiler_checks():
    a,j,e,z,w = map(var,('a','j','e','z','w'))
    p=add(add(sq(sub(sub(j,e),const(2))),sq(sub(sub(z,sq(e)),const(1)))),sq(sub(sub(w,e),a)))
    c=Compiler(p,('e','z'),('w',))
    valid=invalid=0
    for A in range(4):
        for J in range(8):
            base=c.extend(A,J,0,(0,0),(0,))
            assert c.energy(base)==(J,0)
            assert all(base[x]==0 for x in c.coords if x!='j')
            valid+=1
        for E in range(5):
            state=c.extend(A,E+2,1,(E,E*E+1),(E+A,))
            assert c.energy(state)==(E+2,0)
            valid+=1
            for x in c.coords:
                v=state.copy();v[x]+=1
                # Every single-coordinate perturbation except possible external parameter breaks validity.
                assert c.energy(v)[1]>0
                invalid+=1
    rng=random.Random(1)
    for _ in range(100):
        v={x:rng.randrange(0,4) for x in (*c.coords,'a')}
        h,q=c.energy(v)
        if q:
            invalid+=1
    return {'valid_states':valid,'invalid_states':invalid,'modes':len(c.coords),
            'quadratic_residuals':len(c.residuals),'degree':max(map(len,c.h)),
            'expanded_energy_monomials':len(c.h)}


if __name__=='__main__':
    print(json.dumps({'status':'PASS','critical_clock_terms':clock_checks(),
                      'digit_decoding_comparisons':digit_checks(),
                      'dyadic_excess_steps':excess_checks(),'toy_compiler':compiler_checks()},indent=2))
