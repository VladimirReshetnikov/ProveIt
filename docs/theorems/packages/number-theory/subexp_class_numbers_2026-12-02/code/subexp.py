"""
Class numbers of imaginary quadratic fields by relations among prime forms, without a
generating set for the class group.

class_number_subexp(d) returns h(-d) for a fundamental discriminant -d < -4.

  1. Factor base: the primes q <= Y with (-d/q) != -1, each with a prime form f_q.  They
     generate a subgroup H of the class group; nothing is assumed about its index.
  2. Lower bound: products of k distinct split primes with product below sqrt(d)/2 are
     distinct reduced forms, so |H| >= LB, a binomial coefficient computed from the base.
  3. Interval: the Euler product over the primes up to P puts h in an interval I of
     length w, PROVIDED the error bound eps(P, d) holds.  P is taken so large that w < LB.
  4. Relations: for a random exponent vector e, reduce prod f_q^e_q; if its first
     coefficient factors over the base, with signed exponent vector v, then e - v is a
     relation.  The relations found generate a lattice of index D' in Z^k, and |H| | D'.
  5. Stop: as soon as D' has a multiple in I, output that multiple.  It is a multiple of
     |H| in I, and since |H| >= LB > w the only such multiple is h.

The answer is certified (info["certified"]) when LB > w; then it is correct whenever the
error bound of step 3 holds.  The default error bound is the EMPIRICAL 4/sqrt(P)
(classnum.eps_empirical), which is not proved.

Standard library only.  Uses classnum.py for the form arithmetic.
"""
import random
from math import comb, exp, isqrt, log, sqrt, ceil, floor

import classnum as K

P61 = (1 << 61) - 1


# ------------------------------------------------------------------ factor base

def sqrt_mod(r, q):
    """A square root of the quadratic residue r modulo an odd prime q (Tonelli-Shanks; the
    non-residue is found by trying 2, 3, ...)."""
    r %= q
    if r == 0:
        return 0
    if q % 4 == 3:
        return pow(r, (q + 1) // 4, q)
    t, s = q - 1, 0
    while t % 2 == 0:
        t //= 2
        s += 1
    z = next(z for z in range(2, q) if pow(z, (q - 1) // 2, q) == q - 1)
    c, x, b, m = pow(z, t, q), pow(r, (t + 1) // 2, q), pow(r, t, q), s
    while b != 1:
        i, b2 = 0, b
        while b2 != 1:
            b2 = b2 * b2 % q
            i += 1
        g = pow(c, 1 << (m - i - 1), q)
        x, c = x * g % q, g * g % q
        b, m = b * c % q, i
    return x


def raw_prime_form(D, q):
    """(q, b, c) with b^2 - 4qc = D, not reduced, for a prime q with (D/q) != -1."""
    if q == 2:
        b = 1 if D % 2 else (0 if D % 8 == 0 else 2)
    else:
        b = sqrt_mod(D, q)
        if (b - D) % 2:
            b = q - b
    return (q, b, (b * b - D) // (4 * q))


def factor_base(d, Y):
    """List of (q, b_q, reduced form, (D/q)) for the primes q <= Y with (D/q) != -1."""
    D = -d
    base = []
    for q in K.primes_upto(Y):
        s = K.kronecker(D, q)
        if s == -1:
            continue
        _, b, c = raw_prime_form(D, q)
        base.append((q, b, K.reduce_form(q, b, c), s))
    return base


def subgroup_lower_bound(d, split):
    """max over k of C(n, k), where the product of any k distinct primes among the first n
    split primes is below sqrt(d)/2.  A lower bound for the order of the subgroup they
    generate (Lemma 2.1 of the paper).  Returns (bound, k, n)."""
    best = (1, 0, 0)
    for k in range(1, len(split) + 1):
        n = 0
        for m in range(k, len(split) + 1):
            prod = 1
            for q in split[m - k:m]:
                prod *= q
            if 4 * prod * prod < d:
                n = m
            else:
                break
        if n == 0:
            break
        if comb(n, k) > best[0]:
            best = (comb(n, k), k, n)
    return best


# ------------------------------------------------------------------ relations

def phi(e, forms, D):
    """prod forms[i]^e[i] for non-negative exponents, by simultaneous square-and-multiply."""
    acc = K.identity(D)
    nb = max(e).bit_length() if e else 0
    for j in range(nb - 1, -1, -1):
        acc = K.compose(acc, acc, D)
        for i, x in enumerate(e):
            if (x >> j) & 1:
                acc = K.compose(acc, forms[i], D)
    return acc


def phi_signed(v, forms, D):
    pos = [x if x > 0 else 0 for x in v]
    neg = [-x if x < 0 else 0 for x in v]
    return K.compose(phi(pos, forms, D), K.inverse(phi(neg, forms, D)), D)


def smooth_vector(form, base):
    """Signed exponent vector v with prod f_q^v_q = form, or None if the first coefficient
    of the (reduced) form does not factor over the base."""
    a, b, _ = form
    v = [0] * len(base)
    for i, (q, bq, _, _) in enumerate(base):
        if a % q == 0:
            t = 0
            while a % q == 0:
                a //= q
                t += 1
            v[i] = t if (b - bq) % (2 * q) == 0 else -t
            if a == 1:
                break
    return v if a == 1 else None


def random_relation(base, forms, D, B, rng, stats):
    while True:
        e = [rng.randrange(B) for _ in base]
        stats["trials"] += 1
        v = smooth_vector(phi(e, forms, D), base)
        if v is not None:
            return [x - y for x, y in zip(e, v)]


# ------------------------------------------------------------------ lattice index

def independent_rows(rows, k):
    """Indices of k rows that are independent modulo 2^61 - 1 (hence over Q), or None."""
    piv = {}                       # column -> reduced row
    chosen = []
    for idx, r in enumerate(rows):
        w = [x % P61 for x in r]
        for col in range(k):
            if w[col] == 0:
                continue
            if col in piv:
                p = piv[col]
                f = w[col]
                w = [(x - f * y) % P61 for x, y in zip(w, p)]
            else:
                inv = pow(w[col], P61 - 2, P61)
                piv[col] = [x * inv % P61 for x in w]
                chosen.append(idx)
                break
        if len(chosen) == k:
            return chosen
    return None


def bareiss_det(mat):
    """Determinant of a square integer matrix by fraction-free elimination."""
    a = [row[:] for row in mat]
    n = len(a)
    sign, prev = 1, 1
    for i in range(n - 1):
        if a[i][i] == 0:
            sw = next((r for r in range(i + 1, n) if a[r][i] != 0), None)
            if sw is None:
                return 0
            a[i], a[sw] = a[sw], a[i]
            sign = -sign
        ai = a[i]
        for r in range(i + 1, n):
            ar = a[r]
            f = ar[i]
            a[r] = [0] * (i + 1) + [(ar[c] * ai[i] - f * ai[c]) // prev for c in range(i + 1, n)]
        prev = ai[i]
    return sign * a[n - 1][n - 1]


def triangularise(rows, k, M):
    """The lattice generated by the rows and M * Z^k: a triangular basis and its index in
    Z^k.  All arithmetic is modulo M."""
    rows = [[x % M for x in r] for r in rows]
    basis, index = [], 1
    for col in range(k):
        piv = [0] * k
        piv[col] = M
        for ri, r in enumerate(rows):
            rc = r[col]
            if rc == 0:
                continue
            pc = piv[col]
            g, x, y = K._xgcd(pc, rc)
            u, w = pc // g, rc // g
            new_piv = [0] * col + [g] + [(x * p + y * t) % M for p, t in zip(piv[col + 1:], r[col + 1:])]
            rows[ri] = [0] * (col + 1) + [(u * t - w * p) % M for p, t in zip(piv[col + 1:], r[col + 1:])]
            piv = new_piv
        basis.append(piv)
        index *= piv[col]
    return basis, index


def absorb(basis, k, M, r):
    """Add one vector to a lattice given by a triangular basis, modulo M (a multiple of the
    exponent of Z^k / lattice).  Only the pivot row and the vector are combined in each
    column.  Returns the new index."""
    r = [x % M for x in r]
    for col in range(k):
        rc = r[col]
        if rc == 0:
            continue
        piv = basis[col]
        pc = piv[col]
        g, x, y = K._xgcd(pc, rc)
        u, w = pc // g, rc // g
        basis[col] = [0] * col + [g] + [(x * p + y * t) % M for p, t in zip(piv[col + 1:], r[col + 1:])]
        r = [0] * (col + 1) + [(u * t - w * p) % M for p, t in zip(piv[col + 1:], r[col + 1:])]
    index = 1
    for col in range(k):
        index *= basis[col][col]
    return index


class RelationLattice:
    """The lattice generated by the relations added so far; index() is its index in Z^k,
    or None while the rank is below k."""

    def __init__(self, k):
        self.k = k
        self.pending = []
        self.basis = None
        self.M = None

    def add(self, r):
        self.pending.append(r)

    def index(self):
        k = self.k
        if self.M is None:
            if len(self.pending) < k:
                return None
            sel = independent_rows(self.pending, k)
            if sel is None:
                return None
            d0 = abs(bareiss_det([self.pending[i] for i in sel]))
            if d0 == 0:
                return None
            self.basis, self.M = triangularise(self.pending, k, d0)
            self.pending = []
        else:
            for r in self.pending:
                new = absorb(self.basis, k, self.M, r)
                if new != self.M:
                    self.M = new      # the index is the order of Z^k / lattice
                    self.basis = [row[:i + 1] + [x % new for x in row[i + 1:]]
                                  for i, row in enumerate(self.basis)]
            self.pending = []
        return self.M


# ------------------------------------------------------------------ the algorithm

def default_Y(d):
    """exp(sqrt(log d loglog d) / 2), the choice of the analysis."""
    return max(12, ceil(exp(0.5 * sqrt(log(d) * log(log(d))))))


_PRIMES = []


def _primes(P):
    global _PRIMES
    if not _PRIMES or _PRIMES[-1] < P:
        _PRIMES = K.primes_upto(max(P, 1 << 16))
    return _PRIMES


class EulerProduct:
    """sqrt(d)/pi * prod_{q <= P} (1 - chi(q)/q)^(-1), extended as P grows."""

    def __init__(self, d):
        self.d, self.D = d, -d
        self.pos, self.logval = 0, log(sqrt(d) / 3.141592653589793)

    def value(self, P):
        pr = _primes(P)
        D, i, acc = self.D, self.pos, 0.0
        while i < len(pr) and pr[i] <= P:
            q = pr[i]
            if q == 2:
                s = K.kronecker(D, 2)
            else:
                r = D % q
                s = 0 if r == 0 else (1 if pow(r, (q - 1) >> 1, q) == 1 else -1)
            if s:
                acc -= log(1 - s / q)
            i += 1
        self.pos = i
        self.logval += acc
        return exp(self.logval)


def interval(d, P, eps_fn, ht=None):
    if ht is None:
        ht = EulerProduct(d).value(P)
    eps = eps_fn(P, d)
    lo = max(1, ceil(ht * exp(-eps)))
    hi = floor(ht * exp(eps))
    return ht, eps, lo, hi


def choose_parameters(d, eps_fn=K.eps_empirical, P_cap=1 << 25, Y=None):
    """Y and P with interval length below the lower bound for |H| if possible: Y is doubled
    from default_Y(d) up to max((sqrt(d)/2)^(1/2), 200) (or sqrt(d)/2 if that is smaller),
    and P is doubled up to P_cap."""
    ys = [Y] if Y else []
    if not ys:
        y = default_Y(d)
        y_max = max(y, min(isqrt(d) // 2, max(isqrt(isqrt(d) // 2), 200)))
        while y < y_max:
            ys.append(y)
            y *= 2
        ys.append(y_max)
    best = None
    euler, cache = EulerProduct(d), {}
    for y in ys:
        base = factor_base(d, y)
        split = [q for q, _, _, s in base if s == 1]
        lb = subgroup_lower_bound(d, split)
        P = 64
        while True:
            if P not in cache:
                cache[P] = euler.value(P)
            ht, eps, lo, hi = interval(d, P, eps_fn, cache[P])
            if hi - lo + 1 < lb[0] or 2 * P > P_cap:
                break
            P *= 2
        best = dict(Y=y, base=base, split=split, LB=lb[0], LB_k=lb[1], LB_n=lb[2],
                    P=P, ht=ht, eps=eps, lo=lo, hi=hi, width=hi - lo + 1)
        if best["width"] < best["LB"]:
            break
    return best


def params_for(d, primes, P, eps_fn=K.eps_empirical):
    """Parameters with a prescribed factor base (a list of primes) and a prescribed P."""
    D = -d
    base = []
    for q in primes:
        s = K.kronecker(D, q)
        if s != -1:
            _, b, c = raw_prime_form(D, q)
            base.append((q, b, K.reduce_form(q, b, c), s))
    split = [q for q, _, _, s in base if s == 1]
    lb = subgroup_lower_bound(d, split)
    ht, eps, lo, hi = interval(d, P, eps_fn)
    return dict(Y=max(primes), base=base, split=split, LB=lb[0], LB_k=lb[1], LB_n=lb[2],
                P=P, ht=ht, eps=eps, lo=lo, hi=hi, width=hi - lo + 1)


def class_number_subexp(d, eps_fn=K.eps_empirical, rng=None, info=None, params=None,
                        P_cap=1 << 25, Y=None):
    """h(-d), or None if no multiple of the index is isolated after 20k + 200 relations
    (possible only when the answer is not certified)."""
    rng = rng or random.Random(d)
    par = params or choose_parameters(d, eps_fn, P_cap, Y)
    D = -d
    base = par["base"]
    k = len(base)
    forms = [f for _, _, f, _ in base]
    lo, hi = par["lo"], par["hi"]
    B = 32 * k * d                      # >= 31 k h + h, since h <= d
    stats = {"trials": 0}
    lat = RelationLattice(k)
    nrel = 0
    while True:
        lat.add(random_relation(base, forms, D, B, rng, stats))
        nrel += 1
        if nrel > 20 * k + 200:
            return None
        if nrel < k:
            continue
        idx = lat.index()
        if idx is None:
            continue
        m = hi // idx
        if m * idx >= lo and (m - 1) * idx < lo:
            if info is not None:
                info.update({key: par[key] for key in ("Y", "P", "LB", "LB_k", "LB_n", "ht",
                                                       "eps", "lo", "hi", "width")})
                info.update(k=k, B=B, relations=nrel, trials=stats["trials"], index=idx,
                            certified=par["LB"] > par["width"], basis=lat.basis)
            return m * idx
