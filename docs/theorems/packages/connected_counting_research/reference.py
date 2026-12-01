"""Reference implementation of the transfer, not the imported fast model counter.
All arithmetic in the parameter schedule, projection and estimator is exact.
The default DPLL backend is only for small checks; replace it with the imported
fixed-width #CNF machine to obtain the complexity theorem. rng.getrandbits
must supply independent fair bits for the stated probability bounds.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from collections import Counter
from math import comb, isqrt
import random


def ceildiv(a, b):
    return -(-a // b)


def ceil_log2_ratio(a, b=1):
    """ceil(log2(a/b)), for a >= b > 0."""
    assert a >= b > 0
    return (ceildiv(a, b)-1).bit_length()


def ceiling(x):
    return ceildiv(x.numerator, x.denominator)


@dataclass(frozen=True)
class Graph:
    lits: tuple           # one signed literal for each vertex
    edges: tuple          # pairs of 0-based vertex indices


@dataclass(frozen=True)
class Family:
    n: int                # witness variables 1..n
    extra: int = 0        # additional visible variables n+1..n+extra
    hard: tuple = ()      # tuple of hard clauses
    forbidden: tuple = ()  # tuple of CNFs required to be false
    graphs: tuple = ()    # tuple of Graphs


class Builder:
    def __init__(self, n, clauses=()):
        self.n = n
        self.clauses = list(map(tuple, clauses))
        self.true = self.new()
        self.add(self.true)

    def new(self):
        self.n += 1
        return self.n

    def add(self, *c):
        self.clauses.append(tuple(c))

    def gate(self, fn, *lits):
        """Unique truth-table extension, including repeated input literals."""
        out = self.new()
        for vals in product((0, 1), repeat=len(lits)):
            self.add(*(l if not v else -l for l, v in zip(lits, vals)),
                     out if fn(*vals) else -out)
        return out

    def less(self, bits, bound):
        """Return a literal for unsigned little-endian bits < bound, O(b) gates."""
        if bound <= 0:
            return -self.true
        if bound >= 1 << len(bits):
            return self.true
        # recurrence from low to high: if bound's high bit is 1,
        # high=0 implies true, otherwise compare low bits.
        lower = -self.true
        for j, bit in enumerate(bits):
            if (bound >> j) & 1:
                lower = self.gate(lambda a, b: (not a) or b, bit, lower)
            else:
                lower = self.gate(lambda a, b: (not a) and b, bit, lower)
        return lower

    def number(self, p):
        bits = tuple(self.new() for _ in range((p-1).bit_length()))
        self.add(self.less(bits, p))
        return bits

    def parity(self, support, target):
        acc = -self.true
        for i in support:
            acc = self.gate(lambda a, b: a ^ b, acc, i)
        self.add(acc if target else -acc)


def compile_family(fam, p, weights, pins=(), hashes=()):
    """Yield (number of variables, CNF) per root tuple; no remote solver used."""
    assert len(weights) == fam.n and all(0 <= a < p for a in weights)
    roots = product(*(range(len(g.lits)) for g in fam.graphs))
    for rr in roots:
        b = Builder(fam.n + fam.extra, fam.hard)
        for literal in pins:
            b.add(literal)
        for support, target in hashes:
            b.parity(support, target)
        for cnf in fam.forbidden:
            z = b.number(p)
            for bit in z:
                for clause in cnf:
                    b.add(-bit, *clause)
        for g, r in zip(fam.graphs, rr):
            b.add(g.lits[r])
            for l in g.lits[:r]:
                b.add(-l)
            color = [b.number(p) for _ in g.lits]
            for v, lit in enumerate(g.lits):
                for bit in color[v]:
                    b.add(lit, -bit)
                    if v == r:
                        b.add(-bit)
            for v, z in g.edges:
                for a, c in zip(color[v], color[z]):
                    b.add(-g.lits[v], -g.lits[z], -a, c)
                    b.add(-g.lits[v], -g.lits[z], a, -c)
        for i, a in enumerate(weights, 1):
            y = b.number(p)
            for bit in y:
                b.add(i, -bit)
            b.add(-i, b.less(y, a))
        yield b.n, tuple(b.clauses)


def dpll_count(n, cnf):
    """Slow exact test backend; handles duplicates, tautologies, and free variables."""
    clauses = []
    for c in cnf:
        c = frozenset(c)
        if not any(-l in c for l in c):
            clauses.append(c)
    def solve(clauses, remaining):
        while True:
            if not clauses:
                return 1 << remaining
            if any(not c for c in clauses):
                return 0
            unit = next((next(iter(c)) for c in clauses if len(c)==1), None)
            if unit is None:
                break
            clauses = [c - {-unit} for c in clauses if unit not in c]
            remaining -= 1
        counts = Counter(abs(l) for c in clauses for l in c)
        v = max(counts, key=counts.get)
        return sum(solve([c - {-l} for c in clauses if l not in c], remaining-1)
                   for l in (v, -v))
    return solve(clauses, n)


def modular_count(fam, p, weights, pins=(), hashes=(), counter=dpll_count):
    return sum(counter(n, cnf) for n, cnf in
               compile_family(fam, p, weights, pins, hashes)) % p


def connected_family(n, edges, *, domination=False, minimal=False, bipartition=False):
    """Simple graph applications; edges 0-based, witness literal i+1."""
    lits = tuple(range(1, n+1))
    edges = tuple(edges)
    graphs = (Graph(lits, edges),)
    if bipartition:
        graphs += (Graph(tuple(-i for i in lits), edges),)
    hard, forbidden = [], []
    extra = 0
    if domination or minimal:
        closed = [{i+1} for i in range(n)]
        for v, z in edges:
            closed[v].add(z+1)
            closed[z].add(v+1)
        for row in closed:
            forbidden.append(tuple((-i,) for i in sorted(row)))
        if minimal:
            from itertools import combinations
            extra = n
            for j, row in enumerate(closed, n+1):
                f = tuple((-i,-k) for i,k in combinations(sorted(row),2))
                hard.extend((-j,*c) for c in f)
                forbidden.append(((-j,), *f))
            for i in lits:
                # forbid failure of (-x_i OR some tight neighborhood containing i)
                forbidden.append(((i,), *( (-(n+j+1),) for j,row in enumerate(closed) if i in row )))
    return Family(n, extra, tuple(hard), tuple(forbidden), graphs)


def pad(fam):
    """Pad witness length to power of 2, shifting visible auxiliary literals."""
    m = 1 << (max(1,fam.n)-1).bit_length()
    d = m-fam.n
    if not d:
        return fam
    def move(l):
        return l if abs(l)<=fam.n else (1 if l>0 else -1)*(abs(l)+d)
    def move_c(c): return tuple(map(move,c))
    return Family(m, fam.extra, tuple(map(move_c,fam.hard)) + tuple((-i,) for i in range(fam.n+1,m+1)),
                  tuple(tuple(map(move_c,f)) for f in fam.forbidden),
                  tuple(Graph(tuple(map(move,g.lits)),g.edges) for g in fam.graphs))


def prime_and_R(n):
    lam = (n+1).bit_length()  # ceil(log2(n+2))
    R = 1 << (lam.bit_length()-1)
    for p in range(R+1, 2*R):
        if all(p%d for d in range(2,isqrt(p)+1)):
            return p,R
    raise AssertionError('Bertrand postulate')


def decision(fam, pins, hashes, zeta, rng, counter=dpll_count):
    p,R = prime_and_R(fam.n)
    J = (1 << ceildiv(3*fam.n,R))*max(1,ceil_log2_ratio(zeta.denominator,zeta.numerator))
    for _ in range(J):
        weights = [rng.getrandbits(R.bit_length()-1) for _ in range(fam.n)]
        if modular_count(fam,p,weights,pins,hashes,counter):
            return True
    return False


def parameters(n, eps, delta):
    lam=(n+1).bit_length(); ell=(lam+1).bit_length()
    z=lam*ell*ell
    w=isqrt(isqrt(z))
    if w**4<z: w+=1
    D=min(n+1,ceildiv(4*n*ell,w))
    B=sum(comb(n,j) for j in range(D))
    G=1 << (ceildiv(2*n,1<<(4*ell))+1)
    H=B+G
    M=ceiling(Fraction(32*H)/eps)
    eta=eps/64
    s=M*M*ceiling(1/(eta*eta))*ceil_log2_ratio(4*(n+1)*delta.denominator,delta.numerator)
    q0=4*(n+1)*(M+1)
    return w,D,B,G,M,s,q0,(n+1)*s*q0


def sample_hash(n,k,w,rng):
    assert n>0 and n&(n-1)==0
    rows=[]
    for _ in range(k):
        support=[]
        for _ in range(w):
            i=1+rng.getrandbits(n.bit_length()-1)
            if rng.getrandbits(1): support.append(i)
        rows.append((tuple(support),rng.getrandbits(1)))
    return tuple(rows)


class BudgetExceeded(Exception): pass


def capped_enum(n, M, q0, exists):
    """Return (capped count, oracle calls). The prefix oracle takes signed pins."""
    stack=[()]; count=calls=0
    while stack and count<M:
        prefix=stack.pop()
        calls+=1
        if calls>q0: raise BudgetExceeded
        if not exists(prefix): continue
        if len(prefix)==n:
            count+=1
        else:
            i=len(prefix)+1
            stack.extend((prefix+(i,),prefix+(-i,)))
    return count,calls


def approximate(fam, eps=Fraction(1,4), delta=Fraction(1,4), *, rng=None, counter=dpll_count):
    """Literal theorem schedule. Enormous constants: not run in the finite tests.
    Supply a fair-bit source (default SystemRandom) and a fast exact #CNF
    implementation for theoretical runtime. Not a practical approximate counter.
    """
    assert 0<eps<=1 and 0<delta<=Fraction(1,2)
    if rng is None: rng=random.SystemRandom()
    fam=pad(fam); n=fam.n
    w,D,B,G,M,s,q0,Q=parameters(n,eps,delta)
    zeta=delta/(2*Q)
    for k in range(n,-1,-1):
        total=0
        for _ in range(s):
            h=sample_hash(n,k,w,rng)
            try:
                c,_=capped_enum(n,M,q0,lambda pre: decision(fam,pre,h,zeta,rng,counter))
            except BudgetExceeded:
                return Fraction(0)
            total+=c
        if 4*total>=s:
            return Fraction((1<<k)*total,s)
    return Fraction(0)
