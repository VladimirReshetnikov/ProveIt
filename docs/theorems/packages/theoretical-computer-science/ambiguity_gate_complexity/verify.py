#!/usr/bin/env python3
"""Small-instance reference compiler and verification; no fast #SAT claimed.
Gate relation literals use 1..(n+i) for earlier wires, then private witnesses.
Every gate has an explicit CNF, a number of witness bits, a budget, and a sign.
"""
from dataclasses import dataclass
from itertools import product
from math import comb
from random import Random
from functools import lru_cache
import json

@dataclass(frozen=True)
class Gate:
    clauses: tuple
    a: int
    B: int
    neg: bool = False

class CNF:
    def __init__(self, n):
        self.n = n
        self.clauses = []
        self.zero = self.new()
        self.add(-self.zero)
    def new(self):
        self.n += 1
        return self.n
    def add(self, *lits):
        self.clauses.append(tuple(lits))
    def gate(self, a, b, f):
        # z=f(a,b); a,b may be signed literals.
        z = self.new()
        for x,y in product((0,1), repeat=2):
            self.add(-a if x else a, -b if y else b, z if f(x,y) else -z)
        return z
    def AND(self,a,b): return self.gate(a,b,lambda x,y:x&y)
    def OR(self,a,b): return self.gate(a,b,lambda x,y:x|y)
    def XOR(self,a,b): return self.gate(a,b,lambda x,y:x^y)
    def lt(self, u, v):
        equal, less = -self.zero, self.zero
        for a,b in zip(u,v):
            less=self.OR(less,self.AND(equal,self.AND(-a,b)))
            equal=self.AND(equal,-self.XOR(a,b))
        return less
    def count(self, extra=()):
        return model_count(self.n, self.clauses+list(extra))


def model_count(n, clauses):
    """Exact DPLL counting with unit propagation and free-variable accounting."""
    def normalize(cs):
        out=set()
        for c in cs:
            c=set(c)
            if any(-v in c for v in c): continue
            out.add(tuple(sorted(c)))
        return tuple(sorted(out))
    def simplify(cs,l):
        return tuple(sorted(set(tuple(x for x in c if x!=-l) for c in cs if l not in c)))
    @lru_cache(None)
    def rec(cs):
        if not cs: return 1
        if () in cs: return 0
        active={abs(l) for c in cs for l in c}
        unit=next((c[0] for c in cs if len(c)==1),None)
        if unit is not None:
            opts=[unit]
        else:
            # Branch on early primary/slot variables before definitional auxiliaries.
            v=min(active)
            opts=[v,-v]
        ans=0
        for l in opts:
            rest=simplify(cs,l)
            if () in rest: continue
            remaining={abs(t) for c in rest for t in c}
            ans += rec(rest) << (len(active)-1-len(remaining))
        return ans
    cs=normalize(clauses)
    active={abs(l) for c in cs for l in c}
    return rec(cs) << (n-len(active))


def mapped(c, earlier, u):
    wires=list(earlier)+list(u)
    return tuple(wires[abs(l)-1] if l>0 else -wires[abs(l)-1] for l in c)


def add_local(F, gate, earlier, output):
    b=-output if gate.neg else output
    flags=[F.new() for _ in range(gate.B)]
    slots=[[F.new() for _ in range(gate.a)] for _ in flags]
    F.add(-b, flags[0])
    for j,e in enumerate(flags):
        for c in gate.clauses: F.add(-e,*mapped(c,earlier,slots[j]))
        for w in slots[j]: F.add(e,-w)
        if j:
            F.add(-e, flags[j-1])
            F.add(-e,F.lt(slots[j-1],slots[j]))
    return [b]+flags


def prefix(n,gates):
    F=CNF(n+len(gates))
    parity=F.zero
    for i,g in enumerate(gates):
        for l in add_local(F,g,range(1,n+i+1),n+i+1):
            parity=F.XOR(parity,l)
    return F,parity


def signed(F,p):
    return F.count([(-p,)])-F.count([(p,)])


def promise_value(n, prior, g):
    F,p=prefix(n,prior)
    earlier=range(1,n+len(prior)+1)
    slots=[[F.new() for _ in range(g.a)] for _ in range(g.B+1)]
    for j,u in enumerate(slots):
        for c in g.clauses: F.add(*mapped(c,earlier,u))
        if j: F.add(F.lt(slots[j-1],u))
    return signed(F,p)


def compiled_count(n,gates,pins=()):
    for i,g in enumerate(gates):
        v=promise_value(n,gates[:i],g)
        assert v>=0, ('negative promise count',i,v)
        if v: return None
    F,p=prefix(n,gates)
    F.add(n+len(gates))  # tests use last wire as output
    for pin in pins: F.add(pin)
    return signed(F,p)


def eval_cnf(clauses, bits):
    return all(any(bits[abs(l)-1] == (l>0) for l in c) for c in clauses)


def count_witness(g,z):
    return sum(eval_cnf(g.clauses,z+u) for u in product((0,1),repeat=g.a))


def brute(n,gates,pins=()):
    total=0; violations=[0]*len(gates)
    for x in product((0,1),repeat=n):
        z=x
        for i,g in enumerate(gates):
            r=count_witness(g,z)
            violations[i]+=comb(r,g.B+1) if r>g.B else 0
            z=z+(int(bool(r)^g.neg),)
        if z[-1] and all(x[abs(l)-1]==(l>0) for l in pins): total+=1
    return total,violations


def relation_cnf(p,a,valid):
    """Full truth table as CNF, with one clause forbidding each invalid tuple."""
    return tuple(tuple(-i if bit else i for i,bit in enumerate(w,1))
                 for w in product((0,1),repeat=p+a) if w not in valid)


def random_gate(rng,p):
    a=rng.randrange(3); B=rng.randint(1,min(3,2**a)); neg=bool(rng.getrandbits(1))
    us=list(product((0,1),repeat=a)); valid=set()
    for z in product((0,1),repeat=p):
        # Deliberately allow some illegal bounds, including on unreachable z.
        r=rng.randrange(len(us)+1)
        for u in rng.sample(us,r): valid.add(z+u)
    return Gate(relation_cnf(p,a,valid),a,B,neg)


def run():
    checks={'binomial_identities':0,'local_cnf_cases':0,'random_circuit_cases':0,
            'admissible_circuits':0,'rejected_circuits':0,'reachable_only_cases':0,
            'pin_checks':0,'promise_checks':0,'dpll_checks':0}
    for B in range(1,25):
        for r in range(B+1):
            for b in (0,1):
                assert sum((-1)**(s+b)*comb(r,s) for s in range(b,r+1))==int(b==int(r>0))
                checks['binomial_identities']+=1
    # Every possible subset of a small witness universe, both signs, all budgets.
    for a in range(3):
        us=list(product((0,1),repeat=a))
        for mask in range(1<<len(us)):
            valid={(0,)+u for i,u in enumerate(us) if mask>>i&1}
            valid|={(1,)+u for i,u in enumerate(us) if not(mask>>i&1)}
            for B in range(1,len(us)+1):
                for neg in (False,True):
                    g=Gate(relation_cnf(1,a,valid),a,B,neg)
                    expect,bad=brute(1,[g]); assert promise_value(1,[],g)==bad[0]
                    checks['promise_checks']+=1
                    assert compiled_count(1,[g])==(None if bad[0] else expect)
                    checks['local_cnf_cases']+=1
    # Gate 1 always outputs zero. Gate 2 exceeds its budget only if gate 1 is 1.
    # Thus its unreachable inputs have two witnesses; its reachable inputs have one.
    g1=Gate(((),),0,1)
    g2=Gate(((2,-3),),1,1) # earlier wires x,y1, then u; y1 OR NOT u
    c=[g1,g2]
    assert count_witness(g2,(0,1))==2 and count_witness(g2,(0,0))==1
    assert promise_value(1,[g1],g2)==0 and compiled_count(1,c)==2
    checks['reachable_only_cases']+=1
    # Flip predecessor to make the bad branch reachable; must reject.
    assert compiled_count(1,[Gate((),0,1),g2]) is None
    checks['reachable_only_cases']+=1
    rng=Random(20261201)
    for _ in range(80):
        n=rng.randint(1,2); gnum=rng.randint(1,3)
        gates=[random_gate(rng,n+i) for i in range(gnum)]
        expect,bad=brute(n,gates)
        for i,g in enumerate(gates):
            if any(bad[:i]): break
            assert promise_value(n,gates[:i],g)==bad[i]
            checks['promise_checks']+=1
        got=compiled_count(n,gates)
        assert got==(None if any(bad) else expect),(n,gates,got,expect,bad)
        checks['random_circuit_cases']+=1
        if any(bad): checks['rejected_circuits']+=1
        else:
            checks['admissible_circuits']+=1
            for bit in (0,1):
                pins=(1 if bit else -1,)
                assert compiled_count(n,gates,pins)==brute(n,gates,pins)[0]
                checks['pin_checks']+=1
    for _ in range(100):
        n=rng.randint(1,6)
        clauses=[tuple(rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randint(0,4))) for _ in range(rng.randint(0,12))]
        assert model_count(n,clauses)==sum(eval_cnf(clauses,x) for x in product((0,1),repeat=n))
        checks['dpll_checks']+=1
    print(json.dumps({'status':'PASS','seed':20261201,'checks':checks,
                      'scope':'Finite reduction checks only; uses DPLL, not AF-E01.'},indent=2))

if __name__=='__main__': run()
