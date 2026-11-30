"""Exact compact moments and truncated Flensted--Jensen integrals.

All arithmetic, including complex arithmetic, is rational. An integer n>=1
supplied to approximant() is the number of terms retained. No dependency
outside the Python standard library.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import comb, prod


@dataclass(frozen=True)
class G:
    """A Gaussian rational."""
    x: F = F(0)
    y: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, "x", F(self.x))
        object.__setattr__(self, "y", F(self.y))

    def __add__(self, other):
        return G(self.x + other.x, self.y + other.y)

    def __neg__(self):
        return G(-self.x, -self.y)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return G(self.x * other.x - self.y * other.y,
                 self.x * other.y + self.y * other.x)

    def conj(self):
        return G(self.x, -self.y)

    def inv(self):
        norm = self.x**2 + self.y**2
        return G(self.x / norm, -self.y / norm)

    def __pow__(self, n):
        if n < 0:
            return self.inv() ** (-n)
        acc, x = ONE, self
        while n:
            if n % 2:
                acc = acc * x
            x = x * x
            n //= 2
        return acc


ZERO, ONE = G(), G(1)


def const(a):
    return {(): a} if a != ZERO else {}


PONE = const(ONE)


def add(p, q):
    r = p.copy()
    for m, x in q.items():
        s = r.get(m, ZERO) + x
        if s == ZERO:
            r.pop(m, None)
        else:
            r[m] = s
    return r


def scale(p, a):
    return {m: x * a for m, x in p.items()} if a != ZERO else {}


def mul(p, q):
    r = {}
    for m, x in p.items():
        for n, y in q.items():
            v = tuple(sorted(m+n))
            r[v] = r.get(v, ZERO) + x*y
    return {m: x for m, x in r.items() if x != ZERO}


def conj(p):
    return {tuple(sorted(-i for i in m)): a.conj() for m, a in p.items()}


def power(p, n):
    acc = PONE
    while n:
        if n % 2:
            acc = mul(acc, p)
        n //= 2
        if n:
            p = mul(p, p)
    return acc


def sub(p, q):
    return add(p, scale(q, G(-1)))


def det(a):
    """Leibniz formula over the polynomial ring."""
    n = len(a)
    total = {}
    for s in permutations(range(n)):
        v = PONE
        for j in range(n):
            v = mul(v, a[j][s[j]])
        if sum(s[i] > s[j] for j in range(n) for i in range(j)) % 2:
            total = sub(total, v)
        else:
            total = add(total, v)
    return total


def det_g(a):
    return det([[const(x) for x in row] for row in a]).get((), ZERO)


def inverse(a):
    n = len(a)
    c = [r[:] + [G(i == j) for j in range(n)] for i,r in enumerate(a)]
    for i in range(n):
        k = next(j for j in range(i,n) if c[j][i] != ZERO)
        c[i], c[k] = c[k], c[i]
        h = c[i][i].inv()
        c[i] = [x*h for x in c[i]]
        for j in range(n):
            if j != i:
                f = c[j][i]
                c[j] = [x-f*y for x,y in zip(c[j],c[i])]
    return [r[n:] for r in c]


def mmul(a,b):
    return [[sum((u*v for u,v in zip(row,col)), ZERO)
             for col in zip(*b)] for row in a]


def pmul(a,b):
    c = []
    for row in a:
        crow = []
        for col in zip(*b):
            total = {}
            for x,y in zip(row,col):
                total = add(total, mul(x,y))
            crow.append(total)
        c.append(crow)
    return c


def minor(a, s):
    return det([[a[i][j] for j in s] for i in s])


def subsets(w):
    # Equal weight thresholds can share a minor with multiplicity.
    vals = sorted(set(w))
    return [(tuple(i for i,x in enumerate(w) if x>=t), t-s)
            for s,t in zip(vals,vals[1:])]


def weighted_product(a, levels):
    v = PONE
    for s, e in levels:
        v = mul(v,power(minor(a,s),e))
    return v


class Haar:
    """Integrate monomials in entries and conjugates of block unitary matrices."""
    def __init__(self, signs):
        self.signs = tuple(signs)
        n = self.n = len(signs)
        self.blocks = {s: [i for i,z in enumerate(signs) if z == s]
                       for s in set(signs)}
        self.k = [[{(1+n*i+j,):ONE} if signs[i]==signs[j] else {}
                   for j in range(n)] for i in range(n)]

    def index(self, t):
        return divmod(abs(t)-1, self.n)

    def projector(self, i, j, previous):
        v = const(G(i==j))
        for c in previous:
            v = sub(v, mul(self.k[i][c],conj(self.k[j][c])))
        return v

    @lru_cache(None)
    def moment(self, m):
        if not m:
            return F(1)
        last = max(self.index(t)[1] for t in m)
        block = self.blocks[self.signs[last]]
        previous = tuple(c for c in block if c<last)
        pos = sorted(self.index(t)[0] for t in m if t>0 and self.index(t)[1]==last)
        neg = sorted(self.index(t)[0] for t in m if t<0 and self.index(t)[1]==last)
        if len(pos)!=len(neg):
            return F(0)
        remain = tuple(t for t in m if self.index(t)[1]!=last)
        d = len(block)-len(previous)
        if len(block)==1:
            return self.moment(remain)
        @lru_cache(None)
        def pair(rows, cols):
            if not rows:
                return PONE
            v = {}
            for j, mult in Counter(cols).items():
                rest = list(cols)
                rest.remove(j)
                term = mul(self.projector(rows[0],j,previous),
                           pair(rows[1:],tuple(rest)))
                v = add(v,scale(term,G(mult)))
            return v
        q = pair(tuple(pos),tuple(neg))
        value = sum(a.x*self.moment(tuple(sorted(remain+s))) for s,a in q.items())
        return value/prod(range(d,d+len(pos)))

    def integrate(self,p):
        return sum((a*G(self.moment(m)) for m,a in p.items()), ZERO)


class Coefficient:
    """Literal numerator P, positive denominator Q and compact norm c0."""
    def __init__(self, signs, l, g):
        if not signs or len(signs)!=len(l) or set(signs)-{-1,1}:
            raise ValueError("bad signs or parameter")
        g = [[x if isinstance(x,G) else G(x) for x in row] for row in g]
        n = len(signs)
        if len(g)!=n or any(len(r)!=n for r in g):
            raise ValueError("invalid matrix size")
        if any(sum((g[i][t]*G(signs[t])*g[j][t].conj() for t in range(n)),
                   ZERO) != G(signs[i] if i==j else 0)
               for i in range(n) for j in range(n)):
            raise ValueError("matrix is outside the indicated unitary group")
        self.haar = Haar(signs)
        k = self.haar.k
        def rho(i,compact):
            return sum((l[i]>x)-(l[i]<x) for j,x in enumerate(l)
                       if not compact or signs[i]==signs[j])
        mu = [(x+rho(i,False))//2 for i,x in enumerate(l)]
        lam = [x-rho(i,True) for i,x in enumerate(mu)]
        w = [-x for x in mu]
        a, b = min(lam), min(w)
        l_levels, w_levels = subsets(lam),subsets(w)
        h = [[g[i][j] if signs[i]==signs[j] else ZERO
              for j in range(n)] for i in range(n)]
        z = mmul(inverse(h),g)
        # k^* z k = I + k^* (z-I) k, using exact unitarity first.
        off = [[const(z[i][j]-G(i==j)) for j in range(n)] for i in range(n)]
        adj = [[conj(k[j][i]) for j in range(n)] for i in range(n)]
        zk = pmul(pmul(adj,off),k)
        for i in range(n):
            zk[i][i] = add(zk[i][i],PONE)
        ak = pmul([[const(x) for x in row] for row in h],k)
        num = weighted_product(k,l_levels)
        self.c0 = self.haar.integrate(mul(num,conj(num))).x
        self.dim = prod(comb(n,len(s))**e for s,e in l_levels)
        if self.c0 < F(1,self.dim):
            raise ArithmeticError("normalization violates the trace lower bound")
        scalar = det_g(h)**(a+b) * det_g(g)**(-b)
        self.P = scale(mul(weighted_product(ak,l_levels),conj(num)),scalar)
        self.Q = weighted_product(zk,w_levels)
        self.den_exp = 2*sum(e*min(sum(signs[i]==sgn for i in s)
                                   for sgn in (1,-1)) for s,e in w_levels)
        self.num_exp = n*max(a+b,0) + sum(e*len(s) for s,e in l_levels)
        # The sum of |real part|+|imag part| bounds the Frobenius norm.
        self.H = max(F(1), sum(abs(x.x)+abs(x.y) for row in g for x in row))
        self.v = self.H**(-self.den_exp)

    def approximant(self,n):
        if n<1:
            raise ValueError("positive truncation required")
        diff, acc = sub(PONE,self.Q),{}
        for _ in range(n):
            acc = add(PONE,mul(diff,acc))
            if not diff:
                break
        return self.haar.integrate(mul(self.P,acc))*G(1/self.c0)

    def error_bound(self,n):
        if self.Q == PONE:
            return F(0) if n>=1 else self.H**self.num_exp/self.c0
        return self.H**self.num_exp*(1-self.v)**n/(self.v*self.c0)
