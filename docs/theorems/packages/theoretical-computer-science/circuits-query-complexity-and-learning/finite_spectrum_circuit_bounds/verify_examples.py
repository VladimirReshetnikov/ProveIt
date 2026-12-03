#!/usr/bin/env python3
"""Small exact checks of the paper's reductions (standard library only).

The brute-force/DPLL counts below are deliberately tiny; they are not an
implementation or verification of the imported subexponential algorithm.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from collections import Counter, defaultdict
from math import prod
import random


def bits(n):
    return product((0, 1), repeat=n)


def pol_add(a, b):
    out = [F(0)] * max(len(a), len(b))
    for i, x in enumerate(a): out[i] += x
    for i, x in enumerate(b): out[i] += x
    return out


def pol_mul(a, b):
    out = [F(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): out[i+j] += x*y
    return out


def ev(p, x):
    t = F(0)
    for a in reversed(p): t = t*x+a
    return t


def interpolate(xs, ys):
    p = [F(0)]
    for i, x in enumerate(xs):
        q = [F(ys[i])]
        for j, a in enumerate(xs):
            if i != j: q = pol_mul(q, [F(-a, x-a), F(1, x-a)])
        p = pol_add(p, q)
    return p


class CNF:
    """All primary/gate bits are declared; gate constraints are parsimonious."""
    def __init__(self):
        self.n = 0
        self.clauses = []
    def var(self):
        self.n += 1
        return self.n
    def const(self, value):
        z = self.var(); self.clauses.append((z if value else -z,)); return z
    def gate(self, a, b, fn):
        z = self.var()
        for x,y in bits(2):
            self.clauses.append((a if x==0 else -a,
                                 b if y==0 else -b,
                                 z if fn(x,y) else -z))
        return z
    def lut(self, ins, table):
        """Tiny exact lookup, solely to construct the sample clause generator."""
        if not ins: return self.const(table[0])
        if len(ins)==1:
            return self.gate(ins[0], ins[0], lambda x,_: table[x])
        half = len(table)//2
        l = self.lut(ins[1:], table[:half]); r = self.lut(ins[1:],table[half:])
        a = self.gate(ins[0], l, lambda x,y: (not x) and y)
        b = self.gate(ins[0], r, lambda x,y: x and y)
        return self.gate(a,b,lambda x,y: x or y)
    def pin(self, x, v): self.clauses.append((x if v else -x,))


def exact_count(n, clauses):
    """Tiny DPLL count with free-variable accounting; independent of circuit semantics."""
    def normalize(cs):
        out = set()
        for c in cs:
            c = frozenset(c)
            if any(-x in c for x in c): continue
            out.add(tuple(sorted(c)))
        return tuple(sorted(out))
    def assign(cs, lit):
        return normalize(tuple(tuple(x for x in c if x != -lit)
                               for c in cs if lit not in c))
    @lru_cache(None)
    def rec(cs, rem):
        if () in cs: return 0
        if not cs: return 1 << len(rem)
        units = [c[0] for c in cs if len(c)==1]
        if units:
            l = units[0]
            return rec(assign(cs,l), rem-{abs(l)})
        # Remove isolated variables up front for efficiency.
        active = frozenset(abs(x) for c in cs for x in c)
        free = rem-active
        if free: return (1<<len(free))*rec(cs,active)
        var = Counter(abs(x) for c in cs for x in c).most_common(1)[0][0]
        return rec(assign(cs,var),rem-{var})+rec(assign(cs,-var),rem-{var})
    return rec(normalize(clauses),frozenset(range(1,n+1)))


# One input u, one witness z. a=u; b=1-z. Thus h(0)=-1, h(1)=1,
# and for u=1 there is overlap between positive and negative witnesses.
def gap_direct(u): return sum(u-(1-z) for z in (0,1))

def gap_copy(builder,u):
    z=builder.var(); t=builder.var()
    b=builder.gate(z,z,lambda x,_:1-x)
    builder.clauses += [(t,u),(-t,b)]
    return t


def cnf_moment(rows, exps, pattern=None):
    """rows are (three address bits, three true-literal bits), length a power of two."""
    ell = (len(rows)-1).bit_length()
    assert len(rows)==2**ell
    cnf=CNF(); j=[cnf.var() for _ in range(ell)]
    addr=[cnf.lut(j,[row[0][i] for row in rows]) for i in range(3)]
    if pattern is not None:
        cond=cnf.lut(j,[int(row[1]==pattern) for row in rows]); cnf.pin(cond,1)
    ts=[gap_copy(cnf,a) for a,e in zip(addr,exps) for _ in range(e)]
    if not ts:
        return exact_count(cnf.n,cnf.clauses),0,cnf.n,len(cnf.clauses)
    par=ts[0]
    for t in ts[1:]: par=cnf.gate(par,t,lambda x,y:x^y)
    even=exact_count(cnf.n,cnf.clauses+[( -par,)])
    odd=exact_count(cnf.n,cnf.clauses+[(par,)])
    return even,odd,cnf.n,len(cnf.clauses)+1


def direct_moment(rows, exps, pattern=None):
    return sum(prod(gap_direct(a)**e for a,e in zip(addrs,exps))
               for addrs,signs in rows if pattern is None or signs==pattern)


def energy_direct(y, rows):
    B=sum((x*(1-x))**2 for x in y)
    V=sum(prod((y[a] if sig==0 else 1-y[a])**2
               for a,sig in zip(addrs,signs)) for addrs,signs in rows)
    return B,V


def energy_moments(P, rows, use_cnf=False):
    one_minus=pol_add([F(1)],[-x for x in P])
    Q=[pol_mul(P,P),pol_mul(one_minus,one_minus)]
    R=pol_mul(Q[0],Q[1])
    B=sum(c*sum(gap_direct(u)**e for u in (0,1)) for e,c in enumerate(R))
    V=F(0)
    calls=0
    for pattern in bits(3):
        if not any(row[1]==pattern for row in rows): continue
        for e in product(*(range(len(Q[s])) for s in pattern)):
            coeff=prod(Q[s][a] for s,a in zip(pattern,e))
            if not coeff: continue
            if use_cnf:
                plus,minus,*_=cnf_moment(rows,e,pattern); moment=plus-minus
                assert moment==direct_moment(rows,e,pattern)
            else: moment=direct_moment(rows,e,pattern)
            V+=coeff*moment; calls+=1
    return B,V,calls


class IntState:
    """Exact real state, using unnormalized Hadamards and a common sqrt(2)^h divisor."""
    def __init__(self): self.a={0:1}; self.h=0
    def H(self,q):
        new=defaultdict(int); mask=1<<q
        for i,c in self.a.items():
            new[i&~mask]+=c
            new[i|mask]+=(-c if i&mask else c)
        self.a={i:c for i,c in new.items() if c}; self.h+=1
    def controlled_X(self,controls,target):
        mask=sum(1<<q for q in controls)
        self.a={i^((1<<target) if i&mask==mask else 0):c for i,c in self.a.items()}
    def probability(self,qs):
        mask=sum(1<<q for q in qs)
        return F(sum(c*c for i,c in self.a.items() if i&mask==mask),2**self.h)


def quantum_moment(exponent):
    """C(u): H random qubit, output=AND(u,random). p(0)=0, p(1)=1/2."""
    st=IntState(); st.H(0); outs=[]
    for k in range(exponent):
        u,coin,o=3*k+1,3*k+2,3*k+3
        st.controlled_X([0],u)  # Retained, shared uniform index.
        st.H(coin); st.controlled_X([u,coin],o); outs.append(o)
    assert st.probability([])==1
    return 2*st.probability(outs)


def main():
    rng=random.Random(20261201)
    for r in range(1,9):
        for _ in range(30):
            xs=rng.sample(range(-100,101),r); ys=[rng.randrange(2) for _ in xs]
            P=interpolate(xs,ys)
            assert len(P)<=r and [ev(P,x) for x in xs]==ys
    print('Lagrange decoder: 240 exact random finite-spectrum checks passed.')
    assert [gap_direct(u) for u in (0,1)]==[-1,1]
    # Two clauses, with repeated variable names and a mixed sign pattern.
    yes=[((0,0,1),(0,0,0)),((0,1,1),(1,1,1))]
    no=[((0,0,0),(0,0,0)),((0,0,0),(1,1,1))]
    ledger=[]
    for rows in (yes,no):
        for e in [(0,0,0),(1,0,0),(0,1,0),(1,1,0),(1,1,1),(2,1,0),(0,2,1)]:
            for pattern in (None,rows[0][1],rows[1][1]):
                plus,minus,v,m=cnf_moment(rows,e,pattern)
                assert plus-minus==direct_moment(rows,e,pattern)
                ledger.append((v,m,plus,minus))
    print(f'Signed CNF compiler: {len(ledger)} even-minus-odd checks passed; '
          f'max {max(a[0] for a in ledger)} variables, {max(a[1] for a in ledger)} clauses.')
    P=interpolate([-1,1],[0,1]); y=[ev(P,gap_direct(u)) for u in (0,1)]
    for rows in (yes,no):
        B,V,calls=energy_moments(P,rows,use_cnf=True)
        assert (B,V)==energy_direct(y,rows)
        print(f'Exact energy via CNF moments: B={B}, V={V}; {calls} clause moments.')
    assert energy_direct(y,yes)==(0,0)
    assert energy_direct(y,no)==(0,1)
    # A deliberately inaccurate readout; the un-squared sum may cancel.
    fake=[F(2)]+[F(1,2)]*8
    assert sum(t*(1-t) for t in fake)==0
    assert sum((t*(1-t))**2 for t in fake)>F(1,256)
    print('Malformed-guess test: unsquared cancellation rejected by the square energy.')
    eps=F(1,1024); perturbed=[eps,1-eps]
    B,V=energy_direct(perturbed,yes)
    assert B<=4*2*eps**2 and V<=16*2*eps**2
    assert B<F(1,256) and V<F(1,4)
    # Check soundness for a grid of rational readouts, including invalid ones.
    grid=[F(a,16) for a in range(-4,21)]; accepted=0
    for rows in (yes,no):
        for y in product(grid,repeat=2):
            B,V=energy_direct(y,rows)
            if B<F(1,256) and V<F(1,4):
                rounded=[int(t>F(1,2)) for t in y]
                assert all(abs(t-w)<F(1,8) for t,w in zip(y,rounded))
                assert all(any(rounded[a]==s for a,s in zip(*row)) for row in rows)
                accepted+=1
    print(f'Energy soundness grid: 1250 checks, {accepted} accepted and correctly rounded.')
    for e in range(5):
        expected=sum(p**e for p in (F(0),F(1,2)))
        assert quantum_moment(e)==expected
    print('Quantum shared-index moments: five exact integer-amplitude checks passed.')
    print('All checks passed. These finite tests are not a proof of asymptotic complexity.')

if __name__=='__main__': main()
