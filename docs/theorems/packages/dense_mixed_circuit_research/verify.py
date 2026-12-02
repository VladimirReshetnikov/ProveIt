#!/usr/bin/env python3
"""Finite verification of signed/weighted modular counting reductions.
Standard library only. Uses exhaustive *original-wire* assignments and
propagates uniquely defined Tseitin variables, NOT the upstream fast counter.
"""
from itertools import product
from random import Random
from math import gcd
from collections import Counter


def bit(lit, vals):
    return vals[abs(lit)] ^ (lit < 0)


def direct_eval(a, gates, q, x):
    vals = [False] + list(map(bool, x))
    for gate in gates:
        kind, data = gate
        if kind == 'dnf':
            v = any(all(bit(l, vals) for l in t) for t in data)
        elif kind == 'cnf':
            v = all(any(bit(l, vals) for l in t) for t in data)
        elif kind == 'mod':
            offset, coeffs, table = data
            v = table[(offset + sum(c * vals[i] for i,c in coeffs.items())) % q]
        else:
            raise ValueError(kind)
        vals.append(bool(v))
    return vals


class Builder:
    def __init__(self, n):
        self.n = n
        self.clauses = []
        self.defs = []  # topological definitions of the uniquely forced auxiliary bits

    def add(self, *ls):
        s = set(ls)
        if not any(-l in s for l in s):
            self.clauses.append(tuple(sorted(s)))

    def new(self):
        self.n += 1
        return self.n

    def const(self, value):
        z = self.new()
        self.add(z if value else -z)
        self.defs.append((z, (), (int(value),)))
        return z

    def gate(self, table, *inputs):
        assert len(inputs) <= 2
        z = self.new()
        for j, xs in enumerate(product((0, 1), repeat=len(inputs))):
            self.add(*(l if not v else -l for l,v in zip(inputs,xs)),
                     z if table[j] else -z)
        self.defs.append((z, inputs, tuple(table)))
        return z

    def AND(self,a,b): return self.gate((0,0,0,1),a,b)
    def OR(self,a,b): return self.gate((0,1,1,1),a,b)
    def XOR(self,a,b): return self.gate((0,1,1,0),a,b)

    def add_bits(self, a, b, zero):
        assert len(a)==len(b)
        out=[]; c=zero
        for u,v in zip(a,b):
            d=self.XOR(u,v)
            out.append(self.XOR(d,c))
            c=self.OR(self.AND(u,v),self.AND(d,c))
        return out,c

    def modular_sum(self, original_n, coeffs, offset, q, zero):
        w=(q-1).bit_length()
        def const_bits(x,n): return [-zero if (x>>j)&1 else zero for j in range(n)]
        state=const_bits(offset%q,w)
        for i in range(1,original_n+1):
            c=coeffs.get(i,0)%q
            if not c: continue
            a=state+[zero]
            b=[i if (c>>j)&1 else zero for j in range(w)]+[zero]
            u,_=self.add_bits(a,b,zero)
            diff,carry=self.add_bits(u,const_bits((1<<(w+1))-q,w+1),zero)
            state=[self.OR(self.AND(carry,diff[j]),self.AND(-carry,u[j])) for j in range(w)]
        return state

    def signed_gate(self,y,terms):
        u=self.new()
        self.add(-u,y)
        for term in terms:
            neg=tuple(-l for l in term)
            self.add(y,*neg)
            self.add(-u,*neg)
        return u

    def extend(self, vals):
        vals=list(vals)+[False]*(self.n+1-len(vals))
        for z,inputs,table in self.defs:
            j=0
            for l in inputs: j=2*j+int(bit(l,vals))
            vals[z]=bool(table[j])
        return vals

    def sat(self, vals, clauses=None):
        return all(any(bit(l,vals) for l in c) for c in (self.clauses if clauses is None else clauses))


def ramanujan(q,t):
    # exact divisor formula; independently tested against finite orthogonality
    def mu(n):
        p=2; sign=1
        while p*p<=n:
            if n%p==0:
                n//=p; sign=-sign
                if n%p==0: return 0
            p+=1
        return -sign if n>1 else sign
    return sum(d*mu(q//d) for d in range(1,q+1) if q%d==0 and t%d==0)


def phi(q): return sum(gcd(v,q)==1 for v in range(q))


def compile_base(a,gates,output):
    N=a+len(gates); f=Builder(N); marks=[]; mods=[]
    f.add(output)
    for y,(kind,data) in enumerate(gates,a+1):
        if kind=='dnf': marks.append(f.signed_gate(y,data))
        elif kind=='cnf': marks.append(f.signed_gate(-y,[tuple(-l for l in t) for t in data]))
        elif kind=='mod': mods.append((y,data))
        else: raise ValueError(kind)
    return f,marks,mods


def compiled_count(a,gates,q,output):
    """Executes master formula with exact integers and a finite test backend.
    For each (r,h) constructs CNF including unique parity/accumulator
    definitions, counts all t and parity values in a single exhaustive pass.
    These histograms equal the separate unweighted CNF model counts.
    """
    N=a+len(gates)
    base,marks,mods=compile_base(a,gates,output)
    b=len(mods)
    # Enumerate original variables plus the free selector variables.
    base_assignments=[]
    for xs in product((False,True),repeat=base.n):
        vals=[False]+list(xs)
        if base.sat(vals): base_assignments.append(vals)
    num=0; residues=list(product(range(q),repeat=b))
    for r in residues:
        fixed=[y if table[rj] else -y for (y,(_,_,table)),rj in zip(mods,r)]
        selected=[v for v in base_assignments if all(bit(l,v) for l in fixed)]
        if not selected: continue
        for h in residues:
            coeff=Counter(); offset=0
            for (_, (c,cs,_)),rj,hj in zip(mods,r,h):
                offset+=hj*(c-rj)
                for i,d in cs.items(): coeff[i]+=hj*d
            coeff={i:d%q for i,d in coeff.items() if d%q}
            offset%=q
            f=Builder(base.n); f.clauses=list(base.clauses)
            for l in fixed: f.add(l)
            zero=f.const(False); p=zero
            for u in marks: p=f.XOR(p,u)
            state=f.modular_sum(N,coeff,offset,q,zero)
            hist=Counter()
            for vals in selected:
                v=f.extend(vals)
                assert f.sat(v), 'definitional clauses violated'
                sign=bit(p,v)
                assert sign==(sum(vals[u] for u in marks)%2)
                t=sum(int(bit(l,v))<<j for j,l in enumerate(state))
                assert t==(offset+sum(d*vals[i] for i,d in coeff.items()))%q
                hist[t,sign]+=1
            num+=sum(ramanujan(q,t)*(hist[t,False]-hist[t,True]) for t in range(q))
    den=phi(q)*q**b
    assert num%den==0
    return num//den


def prime_implicant_circuit(a,clauses):
    # Map original signed literals to positive circuit input wire IDs.
    def idx(l): return 2*(abs(l)-1)+1+(l<0)
    gates=[]; n=2*a
    def gate(kind,ts):
        gates.append((kind,ts)); return n+len(gates)
    clauses=[sorted(set(c)) for c in clauses if not any(-l in c for l in c)]
    clauses=[list(map(idx,c)) for c in clauses]
    singles=[]; accept=[]
    for j in range(a): accept.append(-gate('dnf',[(2*j+1,2*j+2)]))
    for c in clauses:
        u=gate('dnf',[(l,) for l in c]); accept.append(u)
        v=gate('dnf',[(l,m) for i,l in enumerate(c) for m in c[i+1:]])
        singles.append(gate('dnf',[(u,-v)]))
    for l in range(1,n+1):
        p=gate('dnf',[(s,) for s,c in zip(singles,clauses) if l in c])
        accept.append(gate('dnf',[(-l,),(p,)]))
    output=gate('cnf',[(l,) for l in accept])
    return gates,output


def test_prime(rng):
    def forces(a,clauses,p):
        for x in product((0,1),repeat=a):
            if any(v is not None and v!=xi for v,xi in zip(p,x)): continue
            vals=[False]+list(map(bool,x))
            if not all(any(bit(l,vals) for l in c) for c in clauses): return False
        return True
    for trial in range(100):
        a=rng.randrange(1,5)
        clauses=[tuple(rng.choice([-1,1])*rng.randrange(1,a+1) for _ in range(rng.randrange(5)))
                 for _ in range(rng.randrange(7))]
        g,out=prime_implicant_circuit(a,clauses)
        want=Counter()
        for p in product((None,0,1),repeat=a):
            if forces(a,clauses,p) and all(not forces(a,clauses,p[:i]+(None,)+p[i+1:]) for i,v in enumerate(p) if v is not None):
                want[sum(v is not None for v in p)]+=1
        got=Counter()
        for x in product((0,1),repeat=2*a):
            if bit(out,direct_eval(2*a,g,2,x)): got[sum(x)]+=1
        assert got==want,(clauses,got,want)
    return 100


def main():
    rng=Random(20261201)
    n_orth=0
    for q in range(2,13):
        for b in range(3):
            vecs=list(product(range(q),repeat=b))
            for d in vecs:
                got=sum(ramanujan(q,sum(x*y for x,y in zip(h,d))%q) for h in vecs)
                assert got==phi(q)*q**b*int(not any(d))
                n_orth+=1
    print('Ramanujan orthogonality (incl. composites):',n_orth,'checks')
    # All states and inputs for a full one-variable modular update.
    n_add=0
    for q in range(2,17):
        for c in range(q):
            for d in range(q):
                f=Builder(1); zero=f.const(False); state=f.modular_sum(1,{1:c},d,q,zero)
                for x in [0,1]:
                    v=f.extend([False,bool(x)])
                    assert f.sat(v)
                    assert sum(int(bit(l,v))<<j for j,l in enumerate(state))==(d+c*x)%q
                    n_add+=1
    print('Parsimonious accumulator truth checks:',n_add)
    # Random dense mixed circuits with constants, signed wires, empty terms,
    # and composite moduli; two modular gates at q=2,3,4.
    n_mix=0
    for q in [2,3,4,5,6]:
        for trial in range(8):
            a=rng.randrange(1,4); g=[]
            n_g=4
            mod_positions={1,3} if q<=4 and trial%2==0 else {2}
            if trial==7: mod_positions=set()
            for j in range(n_g):
                d=a+j
                if j in mod_positions:
                    g.append(('mod',(rng.randrange(q),{i:rng.randrange(q) for i in range(1,d+1)},[rng.randrange(2) for _ in range(q)])))
                else:
                    terms=[tuple(rng.choice([-1,1])*rng.randrange(1,d+1) for _ in range(rng.randrange(4))) for _ in range(rng.randrange(4))]
                    g.append((rng.choice(['dnf','cnf']),terms))
            output=rng.choice([-1,1])*(a+len(g))
            want=sum(bit(output,direct_eval(a,g,q,x)) for x in product((0,1),repeat=a))
            got=compiled_count(a,g,q,output)
            assert got==want,(a,g,q,got,want)
            n_mix+=1
    print('Mixed circuit exact CNF-reduction checks:',n_mix)
    print('Prime implicant enumerator vs independent completion test:',test_prime(rng))
    print('PASS. Finite identity checks only; no fast solver or formal proof verification.')

if __name__=='__main__': main()
