#!/usr/bin/env python3
"""Reference implementation of the reductions in the paper.

Everything here is deterministic field arithmetic EXCEPT the class `Oracle`,
which stands in for the catalogued deterministic factorization algorithm over
prime fields (Input A of the paper).  The stand-in uses the textbook
square-free / distinct-degree / Cantor-Zassenhaus pipeline with a fixed seed;
it is only a black box that returns the complete factorization of a
polynomial over F_p, and it records how often and on which degrees it is
called.

Polynomials are lists of coefficients, lowest degree first, without trailing
zeros.  A field is an object with attributes p, absdeg, zero, one and methods
add, sub, neg, mul, inv, coords, from_coords, basis.

Sections of the paper implemented here:
  Lemma 3.1   qth_root            Lemma 3.2   nonresidue
  Prop. 4.1   kummer_irreducible  Prop. 4.3   artin_schreier_irreducible
  Lemma 5.1   compose             Theorem 1.1 irreducible
  Theorem 1.2 factor_over_extension
  Cor. 6.2    cornacchia
Pure Python, no dependencies.
"""
import random
from math import isqrt


# --------------------------------------------------------------- fields
class PrimeField:
    def __init__(self, p):
        self.p, self.absdeg, self.zero, self.one = p, 1, 0, 1

    def add(self, a, b): return (a + b) % self.p
    def sub(self, a, b): return (a - b) % self.p
    def neg(self, a): return (-a) % self.p
    def mul(self, a, b): return a * b % self.p
    def inv(self, a): return pow(a, -1, self.p)
    def coords(self, a): return [a]
    def from_coords(self, v): return v[0]
    def basis(self): return [1]
    def from_int(self, k): return k % self.p


class Ext:
    """F[x]/(modulus), modulus monic irreducible over F; elements are tuples."""

    def __init__(self, F, modulus):
        self.F, self.mod, self.d = F, list(modulus), len(modulus) - 1
        self.p, self.absdeg = F.p, F.absdeg * self.d
        self.zero = tuple([F.zero] * self.d)
        self.one = tuple([F.one] + [F.zero] * (self.d - 1))

    def _pad(self, a):
        return tuple(list(a) + [self.F.zero] * (self.d - len(a)))

    def gen(self):
        return self._pad(pmod(self.F, [self.F.zero, self.F.one], self.mod))

    def embed(self, c):
        return self._pad([c])

    def from_int(self, k): return self.embed(self.F.from_int(k))
    def add(self, a, b): return tuple(self.F.add(x, y) for x, y in zip(a, b))
    def sub(self, a, b): return tuple(self.F.sub(x, y) for x, y in zip(a, b))
    def neg(self, a): return tuple(self.F.neg(x) for x in a)

    def mul(self, a, b):
        return self._pad(pmod(self.F, pmul(self.F, ptrim(self.F, list(a)), ptrim(self.F, list(b))), self.mod))

    def inv(self, a):
        g, s = pxgcd_inverse(self.F, ptrim(self.F, list(a)), self.mod)
        assert len(g) == 1, 'modulus is not irreducible or element is zero'
        return self._pad(s)

    def coords(self, a):
        out = []
        for x in a:
            out.extend(self.F.coords(x))
        return out

    def from_coords(self, v):
        k = self.F.absdeg
        return tuple(self.F.from_coords(v[i * k:(i + 1) * k]) for i in range(self.d))

    def basis(self):
        out = []
        for i in range(self.d):
            for b in self.F.basis():
                e = [self.F.zero] * self.d
                e[i] = b
                out.append(tuple(e))
        return out


def fpow(F, a, e):
    r = F.one
    while e:
        if e & 1:
            r = F.mul(r, a)
        a = F.mul(a, a)
        e >>= 1
    return r


def frob(F, a, t=1):
    for _ in range(t):
        a = fpow(F, a, F.p)
    return a


# ---------------------------------------------- generic polynomial arithmetic
def ptrim(F, f):
    f = list(f)
    while f and f[-1] == F.zero:
        f.pop()
    return f


def padd(F, f, g):
    n = max(len(f), len(g))
    return ptrim(F, [F.add(f[i] if i < len(f) else F.zero, g[i] if i < len(g) else F.zero) for i in range(n)])


def psub(F, f, g):
    n = max(len(f), len(g))
    return ptrim(F, [F.sub(f[i] if i < len(f) else F.zero, g[i] if i < len(g) else F.zero) for i in range(n)])


def pmul(F, f, g):
    if not f or not g:
        return []
    out = [F.zero] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a == F.zero:
            continue
        for j, b in enumerate(g):
            out[i + j] = F.add(out[i + j], F.mul(a, b))
    return ptrim(F, out)


def pdivmod(F, f, g):
    f = list(f)
    dg = len(g) - 1
    lead_inv = F.inv(g[-1])
    q = [F.zero] * max(0, len(f) - dg)
    for i in range(len(f) - 1, dg - 1, -1):
        c = F.mul(f[i], lead_inv)
        if c != F.zero:
            q[i - dg] = c
            for j in range(dg + 1):
                f[i - dg + j] = F.sub(f[i - dg + j], F.mul(c, g[j]))
    return ptrim(F, q), ptrim(F, f[:dg])


def pmod(F, f, g):
    return pdivmod(F, f, g)[1]


def pmonic(F, f):
    if not f:
        return f
    c = F.inv(f[-1])
    return [F.mul(a, c) for a in f]


def pgcd(F, f, g):
    while g:
        f, g = g, pmod(F, f, g)
    return pmonic(F, f)


def pxgcd_inverse(F, a, m):
    """Returns (gcd(a, m), s) with s*a = gcd (mod m), gcd monic."""
    r0, r1, s0, s1 = list(m), pmod(F, a, m), [], [F.one]
    while r1:
        q, r = pdivmod(F, r0, r1)
        r0, r1 = r1, r
        s0, s1 = s1, psub(F, s0, pmul(F, q, s1))
    c = F.inv(r0[-1])
    return [F.mul(x, c) for x in r0], [F.mul(x, c) for x in s0]


def ppowmod(F, f, e, m):
    r, f = [F.one], pmod(F, f, m)
    while e:
        if e & 1:
            r = pmod(F, pmul(F, r, f), m)
        f = pmod(F, pmul(F, f, f), m)
        e >>= 1
    return r


def pderiv(F, f):
    return ptrim(F, [F.mul(F.from_int(i), f[i]) for i in range(1, len(f))])


def lift(F, f):
    """Coefficients of an F_p-polynomial as elements of F."""
    return [F.from_int(c) for c in f]


# -------------------------------------------------- linear algebra over F_p
class Eliminator:
    """Incremental elimination; finds the first linear relation among vectors."""

    def __init__(self, p):
        self.p, self.rows = p, {}          # pivot -> (vector, combination)

    def add(self, vec, k):
        p = self.p
        vec, comb = list(vec), {k: 1}
        for piv in sorted(self.rows):
            c = vec[piv]
            if c:
                rv, rc = self.rows[piv]
                vec = [(a - c * b) % p for a, b in zip(vec, rv)]
                for j, x in rc.items():
                    comb[j] = (comb.get(j, 0) - c * x) % p
        piv = next((i for i, a in enumerate(vec) if a), None)
        if piv is None:
            return comb                     # relation: sum comb[j] * v_j = 0
        inv = pow(vec[piv], -1, p)
        vec = [a * inv % p for a in vec]
        comb = {j: x * inv % p for j, x in comb.items()}
        for q in list(self.rows):
            rv, rc = self.rows[q]
            c = rv[piv]
            if c:
                self.rows[q] = ([(a - c * b) % p for a, b in zip(rv, vec)],
                                {j: (rc.get(j, 0) - c * comb.get(j, 0)) % p for j in set(rc) | set(comb)})
        self.rows[piv] = (vec, comb)
        return None


def minpoly_fp(p, powers):
    """Minimal polynomial over F_p from an iterator of coordinate vectors of
    1, g, g^2, ...  Returns a monic list of ints."""
    el = Eliminator(p)
    for k, vec in enumerate(powers):
        rel = el.add(vec, k)
        if rel is not None:
            f = [rel.get(j, 0) for j in range(k + 1)]
            c = pow(f[-1], -1, p)
            return [a * c % p for a in f]
    raise AssertionError('no relation found')


def element_minpoly(L, g):
    def powers():
        x = L.one
        while True:
            yield L.coords(x)
            x = L.mul(x, g)
    return minpoly_fp(L.p, powers())


def nullspace(p, cols, n):
    """Basis of {v in F_p^n : sum v_i cols[i] = 0}."""
    el, out = Eliminator(p), []
    for k, c in enumerate(cols):
        rel = el.add(c, k)
        if rel is not None:
            out.append([rel.get(j, 0) for j in range(n)])
    return out


# ------------------------------------------------------- the oracle (Input A)
class Oracle:
    """Complete factorization over F_p.  Stand-in for the catalogued algorithm."""

    def __init__(self, p, seed=142):
        self.p, self.F, self.rng = p, PrimeField(p), random.Random(seed)
        self.calls, self.maxdeg = 0, 0

    def factor(self, f):
        F = self.F
        f = ptrim(F, [c % self.p for c in f])
        assert f, 'zero polynomial'
        self.calls += 1
        self.maxdeg = max(self.maxdeg, len(f) - 1)
        out = {}
        for g, mult in self._squarefree(pmonic(F, f)):
            for h in self._ddf(g):
                out[tuple(h)] = out.get(tuple(h), 0) + mult
        return sorted((list(h), m) for h, m in out.items())

    def roots(self, f):
        return sorted((-h[0]) % self.p for h, _ in self.factor(f) if len(h) == 2)

    def _pth_root(self, f):
        return ptrim(self.F, [f[i] for i in range(0, len(f), self.p)])

    def _squarefree(self, f):
        F, res = self.F, []
        if len(f) <= 1:
            return res
        df = pderiv(F, f)
        if not df:
            return [(h, m * self.p) for h, m in self._squarefree(self._pth_root(f))]
        c = pgcd(F, f, df)
        w = pdivmod(F, f, c)[0]
        i = 1
        while len(w) > 1:
            y = pgcd(F, w, c)
            z = pdivmod(F, w, y)[0]
            if len(z) > 1:
                res.append((z, i))
            w, c = y, pdivmod(F, c, y)[0]
            i += 1
        if len(c) > 1:
            res += [(h, m * self.p) for h, m in self._squarefree(self._pth_root(c))]
        return res

    def _ddf(self, g):
        F, p, out = self.F, self.p, []
        x = [0, 1]
        h, d = x, 0
        while len(g) - 1 >= 2 * (d + 1):
            d += 1
            h = ppowmod(F, h, p, g)
            t = pgcd(F, psub(F, h, x), g)
            if len(t) > 1:
                out += self._edf(t, d)
                g = pdivmod(F, g, t)[0]
                h = pmod(F, h, g) if len(g) > 1 else []
        if len(g) > 1:
            out.append(g)
        return out

    def _edf(self, t, d):
        F, p = self.F, self.p
        if len(t) - 1 == d:
            return [t]
        while True:
            r = ptrim(F, [self.rng.randrange(p) for _ in range(len(t) - 1)])
            if len(r) <= 1:
                continue
            if p == 2:
                a, s = r, r
                for _ in range(d - 1):
                    s = pmod(F, pmul(F, s, s), t)
                    a = padd(F, a, s)
            else:
                a = psub(F, ppowmod(F, r, (p ** d - 1) // 2, t), [1])
            u = pgcd(F, a, t)
            if 1 < len(u) < len(t):
                return self._edf(u, d) + self._edf(pdivmod(F, t, u)[0], d)


# ------------------------------------------------ Section 3: roots, nonresidues
def qth_root(K, c, q, oracle):
    """Lemma 3.1.  c is a q-th power in K, F_p(c) = K.  One oracle call."""
    p = K.p
    chi = element_minpoly(K, c)                    # degree [K:F_p]
    assert len(chi) - 1 == K.absdeg, 'c must generate K over F_p'
    N = [0] * (q * (len(chi) - 1) + 1)             # N(y) = chi(y^q)
    for i, a in enumerate(chi):
        N[q * i] = a
    target = [K.neg(c)] + [K.zero] * (q - 1) + [K.one]          # y^q - c
    for h, _ in oracle.factor(N):
        g = pgcd(K, lift(K, h), target)
        if len(g) == 2:
            return K.neg(g[0])
    raise AssertionError('c is not a q-th power')


def nonresidue(p, q, oracle):
    """Lemma 3.2.  Returns (K, c): K = F_p(zeta_q) (or F_p(i) when q = 2 and
    p = 3 mod 4) and c in K that is not a q-th power; x^(q^e) - c is then
    irreducible over K for every e."""
    Fp = PrimeField(p)
    assert q != p
    if q == 2:
        if p % 4 == 1:
            K, c = Fp, p - 1
        else:
            K = Ext(Fp, [1, 0, 1])
            c = K.gen()
    else:
        phi = [1] * q                               # 1 + x + ... + x^(q-1)
        g = oracle.factor(phi)[0][0]
        K = Ext(Fp, g) if len(g) > 2 else None
        if K is None:                               # zeta_q lies in F_p
            K, c = Fp, (-g[0]) % p
        else:
            c = K.gen()
    size = p ** K.absdeg
    while fpow(K, c, (size - 1) // q) == K.one:
        c = qth_root(K, c, q, oracle)
    return K, c


# ----------------------------------------------- Section 4: prime-power degrees
def kummer_irreducible(p, q, e, oracle):
    """Proposition 4.1: irreducible polynomial of degree q^e over F_p, q != p."""
    K, c = nonresidue(p, q, oracle)
    D, m = q ** e, K.absdeg
    if m == 1:
        return [(-c) % p] + [0] * (D - 1) + [1]
    L = Ext(K, [K.neg(c)] + [K.zero] * (D - 1) + [K.one])
    order = p ** m - 1

    def frob_kummer(u, t):
        """u^(p^t) in L = K[theta]/(theta^D - c)."""
        out = [K.zero] * D
        pt = p ** t
        for j, a in enumerate(u):
            if a == K.zero:
                continue
            w, r = divmod(j * pt, D)
            out[r] = K.add(out[r], K.mul(frob(K, a, t % m), fpow(K, c, w % order)))
        return tuple(out)

    reps = L.absdeg // D                            # [L : F_(p^D)]
    for b in L.basis()[1:] + L.basis()[:1]:
        g = L.zero
        for i in range(reps):
            g = L.add(g, frob_kummer(b, D * i))     # trace to the subfield
        if frob_kummer(g, D // q) != g:             # g outside the maximal subfield
            f = element_minpoly(L, g)
            assert len(f) - 1 == D
            return f
    raise AssertionError('no generator found')


def artin_schreier_irreducible(p, e):
    """Proposition 4.3: irreducible polynomial of degree p^e over F_p."""
    Fp = PrimeField(p)
    f = [p - 1, p - 1] + [0] * (p - 2) + [1]        # x^p - x - 1
    for k in range(1, e):
        K = Ext(Fp, f)
        a, b = K.gen(), None
        x = K.one
        for i in range(K.d):
            tr, y = K.zero, x
            for _ in range(K.d):
                tr = K.add(tr, y)
                y = fpow(K, y, p)
            assert all(t == 0 for t in tr[1:])
            if tr[0] != 0:
                b = x
                break
            x = K.mul(x, a)
        assert b is not None
        L = Ext(K, [K.neg(b), K.neg(K.one)] + [K.zero] * (p - 2) + [K.one])   # y^p - y - b
        f = element_minpoly(L, L.gen())
        assert len(f) - 1 == p ** (k + 1)
    return f


# -------------------------------------------------- Section 5: composition
def compose(p, f, g):
    """Lemma 5.1: minimal polynomial of alpha + beta, deg f and deg g coprime."""
    Fp = PrimeField(p)
    if len(f) == 2:
        return g
    if len(g) == 2:
        return f
    K = Ext(Fp, f)
    L = Ext(K, lift(K, g))
    h = element_minpoly(L, L.add(L.embed(K.gen()), L.gen()))
    assert len(h) - 1 == (len(f) - 1) * (len(g) - 1)
    return h


def prime_powers(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1
    if n > 1:
        out.append((n, 1))
    return out


def irreducible(p, n, oracle=None):
    """Theorem 1.1: a monic irreducible polynomial of degree n over F_p."""
    oracle = oracle or Oracle(p)
    f = [0, 1]
    for q, e in prime_powers(n):
        g = artin_schreier_irreducible(p, e) if q == p else kummer_irreducible(p, q, e, oracle)
        f = compose(p, f, g)
    return f


def is_irreducible(F, f):
    """Rabin's test over the finite field F (independent of the constructions)."""
    n = len(f) - 1
    if n < 1:
        return False
    size = F.p ** F.absdeg
    x = [F.zero, F.one]
    h, table = x, {}
    for i in range(1, n + 1):
        h = ppowmod(F, h, size, f)
        table[i] = h
    if psub(F, table[n], pmod(F, x, f)):
        return False
    for r, _ in prime_powers(n):
        if len(pgcd(F, psub(F, table[n // r], x), f)) != 1:
            return False
    return True


# ------------------------------------- Theorem 1.2: factoring over extensions
def _pth_root_poly(K, f):
    t = K.absdeg - 1
    return ptrim(K, [frob(K, f[i], t) for i in range(0, len(f), K.p)])


def _squarefree(K, f):
    res = []
    if len(f) <= 1:
        return res
    df = pderiv(K, f)
    if not df:
        return [(h, m * K.p) for h, m in _squarefree(K, _pth_root_poly(K, f))]
    c = pgcd(K, f, df)
    w = pdivmod(K, f, c)[0]
    i = 1
    while len(w) > 1:
        y = pgcd(K, w, c)
        z = pdivmod(K, w, y)[0]
        if len(z) > 1:
            res.append((z, i))
        w, c = y, pdivmod(K, c, y)[0]
        i += 1
    if len(c) > 1:
        res += [(h, m * K.p) for h, m in _squarefree(K, _pth_root_poly(K, c))]
    return res


def _berlekamp(K, f, oracle):
    """Irreducible factors of a monic square-free f over K (Proposition 6.1)."""
    p, n, k = K.p, len(f) - 1, K.absdeg
    if n == 1:
        return [f]

    def flat(v):
        out = []
        for i in range(n):
            out.extend(K.coords(v[i]) if i < len(v) else [0] * k)
        return out

    def unflat(vec):
        return ptrim(K, [K.from_coords(vec[i * k:(i + 1) * k]) for i in range(n)])

    Y = ppowmod(K, [K.zero, K.one], p, f)           # y^p mod f
    cols, Yi = [], [K.one]
    kb = K.basis()
    kb_p = [fpow(K, b, p) for b in kb]
    for i in range(n):
        for j in range(k):
            img = flat([K.mul(kb_p[j], a) for a in Yi])
            img[i * k + j] = (img[i * k + j] - 1) % p
            cols.append(img)
        Yi = pmod(K, pmul(K, Yi, Y), f)
    B = [unflat(v) for v in nullspace(p, cols, n * k)]
    r = len(B)                                      # number of irreducible factors
    factors = [f]
    for v in B:
        if len(factors) == r:
            break
        if len(v) <= 1:
            continue

        def powers():
            x = [K.one]
            while True:
                yield flat(x)
                x = pmod(K, pmul(K, x, v), f)
        mv = minpoly_fp(p, powers())
        roots = oracle.roots(mv)
        assert len(roots) == len(mv) - 1, 'minimal polynomial must split over F_p'
        new = []
        for u in factors:
            parts = []
            for s in roots:
                d = pgcd(K, u, psub(K, v, [K.from_int(s)]))
                if len(d) > 1:
                    parts.append(d)
            new.extend(parts if parts else [u])
        factors = new
    assert len(factors) == r
    return factors


def factor_over_extension(K, f, oracle):
    """Theorem 1.2: complete factorization of f in K[y]; only F_p-root finding
    is requested from the oracle."""
    f = ptrim(K, f)
    lead = f[-1]
    out = []
    for g, mult in _squarefree(K, pmonic(K, f)):
        out += [(h, mult) for h in _berlekamp(K, g, oracle)]
    return lead, sorted(out, key=lambda t: (len(t[0]), [K.coords(a) for a in t[0]]))


# ----------------------------------------------------------- Corollary 6.2
def cornacchia(p, d, oracle):
    """Solve x^2 + d y^2 = p (0 < d < p); returns (x, y) or None."""
    roots = oracle.roots([d % p, 0, 1])
    if not roots:
        return None
    r = max(roots)                                  # p/2 < r < p
    a, b = p, r
    while b * b >= p:
        a, b = b, a % b
    rest = p - b * b
    if rest % d:
        return None
    y = isqrt(rest // d)
    return (b, y) if y * y * d == rest else None
