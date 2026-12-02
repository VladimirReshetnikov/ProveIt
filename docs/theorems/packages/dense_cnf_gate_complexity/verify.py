"""Independent exhaustive and randomized finite validation."""
from itertools import product, combinations
from pathlib import Path
from random import Random
from reference import *

rng = Random(20261201)
checks = {'gate_identity':0, 'long_clause_identity':0, 'circuit_counts':0,
          'conditioned_counts':0, 'threshold_counts':0, 'dpll_crosschecks':0}

for u,h in product((0,1), repeat=2):
    signed = sum((-1)**(b*(1-u)) for b in (0,1)
                 if (b or not u) and (not b or h))
    assert signed == int(u==h)
    checks['gate_identity'] += 1
for d in range(3,9):
    for row in product((0,1), repeat=d+1):
        b,*lits = row
        signed = sum((-1)**a for a in (0,1)
                     if not a or (b and not any(lits)))
        assert signed == int(not b or any(lits))
        checks['long_clause_identity'] += 1

# Independently check the exact counting backend against full enumeration.
for _ in range(80):
    n = rng.randint(1,7)
    F = [tuple(rng.choice((-1,1))*rng.randint(1,n)
               for _ in range(rng.randint(0,3))) for _ in range(rng.randint(0,9))]
    want = sum(all(any((row[abs(l)-1]==1)==(l>0) for l in c) for c in F)
               for row in product((0,1),repeat=n))
    assert slow_count(n,F) == want
    checks['dpll_crosschecks'] += 1


def brute(n,gates,out,cond=()):
    total = 0
    for x in product((0,1), repeat=n):
        # Evaluate original raw gate descriptions directly; do not call normalize.
        bits = list(x)
        for cs,inv in gates:
            truth = all(any(bool(bits[abs(l)-1])==(l>0) for l in c) for c in cs)
            bits.append(truth ^ inv)
        val = out if type(out) is bool else bool(bits[abs(out)-1])==(out>0)
        if val and all(bool(bits[abs(l)-1])==(l>0) for l in cond):
            total += 1
    return total

# All graphs on four vertices: each graph is one entire dense CNF gate.
for mask in range(64):
    edges = list(combinations(range(1,5),2))
    cs = [(-u,-v) for i,(u,v) in enumerate(edges) if mask>>i & 1]
    for invert in (False,True):
        gates = [(cs,invert)]
        V,F0,F1,L = compile_counts(4,gates,5,2)
        assert L == 0 and V == 8
        assert slow_count(V,F0)-slow_count(V,F1) == brute(4,gates,5)
        checks['circuit_counts'] += 1

# Mixed depths, long clauses, signs, duplicates, tautologies and empty clauses.
for _ in range(100):
    n = rng.randint(1,5)
    g = rng.randint(0,3)
    gates = []
    for j in range(g):
        cs = []
        for _ in range(rng.randint(0,4)):
            cs.append(tuple(rng.choice((-1,1))*v for v in
                      rng.sample(range(1,n+j+1),rng.randint(0,min(4,n+j)))))
        if rng.random() < .25:
            cs.append((1,-1))
        if cs and rng.random() < .25:
            cs.append(cs[0])
        gates.append((cs,bool(rng.getrandbits(1))))
    out = rng.choice([True,False]+list(range(1,n+g+1))+list(range(-n-g,0)))
    k = rng.randint(2,4)
    V,F0,F1,L = compile_counts(n,gates,out,k)
    assert V <= n+4*g+2*L+4
    assert len(set(F0)) == len(F0) and len(set(F1)) == len(F1)
    for F in (F0,F1):
        assert set(abs(l) for c in F for l in c) == set(range(1,V+1))
    assert slow_count(V,F0)-slow_count(V,F1) == brute(n,gates,out)
    checks['circuit_counts'] += 1
    cond = (rng.choice((-1,1))*rng.randint(1,n+g),)
    assert signed_count(n,gates,out,k,cond) == brute(n,gates,out,cond)
    checks['conditioned_counts'] += 1

# Nontrivial near-endpoint and general small threshold examples.
for n in range(1,8):
    lits = tuple(range(1,n+1))
    for t in range(n+2):
        for kind in (at_most_gate,at_least_gate):
            g = [kind(lits,t)]
            desired = sum((sum(x)<=t if kind==at_most_gate else sum(x)>=t)
                          for x in product((0,1),repeat=n))
            assert signed_count(n,g,n+1,max(2,n)) == desired
            checks['threshold_counts'] += 1

# Reproducible long-clause and dense-gate example.
gates = [([(-1,-2),(-1,-3),(-2,-3),(1,2,3,4)], False),
         ([(-5,), (1,4)],True)]
V,F0,F1,L = compile_counts(4,gates,6,2)
p = Path(__file__).resolve().parent
(p/'example_even.cnf').write_text(dimacs(V,F0))
(p/'example_odd.cnf').write_text(dimacs(V,F1))
a,b = slow_count(V,F0),slow_count(V,F1)
(p/'example.txt').write_text(f'Inputs=4, gates=2, width cutoff=2, long clauses={L}\n'
    f'Compiled variables={V}; even={a}; odd={b}; difference={a-b}\n'
    f'Independent brute count={brute(4,gates,6)}\n')
assert a-b == brute(4,gates,6)
for name,num in checks.items():
    print(f'{name}: {num} passed')
print(f'Total: {sum(checks.values())} passed; example difference={a-b}')
print('These tests verify finite identities only; the fast AF-E01 backend is not implemented.')
