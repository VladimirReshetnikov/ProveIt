"""
Class numbers of imaginary quadratic fields by Shanks's method with Lenstra's stopping
rule (stop when the subgroup found has only one multiple of its order in the interval for
h), applied to prime forms in increasing order.  No generating set is needed.

class_number(d, eps) returns h(-d) for a fundamental discriminant -d < -4, provided the
Euler-product estimate satisfies |log(h / h_tilde(P))| <= eps(P, d).  Under the Riemann
hypothesis for the single L-function L(s, chi_{-d}) the bound C log^2(dP) / (sqrt(P) log P)
holds for an absolute constant C (eps_bound).  That form is far from sharp at accessible
sizes, so the default is the EMPIRICAL bound 4 / sqrt(P) (eps_empirical), which is not proved.

Forms are triples (a, b, c) with b^2 - 4ac = D = -d, kept reduced.  OPS counts compositions.
"""
from math import gcd, isqrt, log, sqrt, pi, exp, ceil, floor

OPS = 0


# ------------------------------------------------------------------ binary quadratic forms

def reduce_form(a, b, c):
    while True:
        if not (-a < b <= a):
            r = b % (2 * a)
            if r > a:
                r -= 2 * a
            c = c - (b - r) * (b + r) // (4 * a)      # keeps b^2 - 4ac fixed
            b = r
        if a > c:
            a, b, c = c, -b, a
            continue
        if a == c and b < 0:
            b = -b
        return (a, b, c)


def _xgcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def compose(f, g, D):
    global OPS
    OPS += 1
    a1, b1, c1 = f
    a2, b2, c2 = g
    s = (b1 + b2) // 2
    g1, u, v = _xgcd(a1, a2)                 # u a1 + v a2 = g1
    g2, x, w = _xgcd(g1, s)                  # x g1 + w s = g2
    u, v = u * x, v * x                      # u a1 + v a2 + w s = g2
    a3 = a1 * a2 // (g2 * g2)
    b3 = (b2 + 2 * (a2 // g2) * (v * (s - b2) - w * c2)) % (2 * a3)
    c3 = (b3 * b3 - D) // (4 * a3)
    return reduce_form(a3, b3, c3)


def identity(D):
    b = D % 2
    return reduce_form(1, b, (b * b - D) // 4)


def inverse(f):
    return reduce_form(f[0], -f[1], f[2])


def power(f, e, D):
    if e < 0:
        f, e = inverse(f), -e
    r = identity(D)
    while e:
        if e & 1:
            r = compose(r, f, D)
        f = compose(f, f, D)
        e >>= 1
    return r


def kronecker(D, q):
    """(D/q) for a prime q."""
    if q == 2:
        if D % 2 == 0:
            return 0
        return 1 if D % 8 in (1, 7) else -1
    r = D % q
    if r == 0:
        return 0
    return 1 if pow(r, (q - 1) // 2, q) == 1 else -1


def prime_form(D, q):
    """A form of first coefficient q, for a prime q with (D/q) != -1."""
    if q == 2:
        b = 1 if D % 2 else (0 if D % 8 == 0 else 2)
    else:
        r = D % q
        b = next(t for t in range(q) if (t * t - r) % q == 0)
        if (b - D) % 2:
            b = q - b
    return reduce_form(q, b, (b * b - D) // (4 * q))


def primes_upto(B):
    s = bytearray([1]) * (B + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(B) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, B + 1, i)))
    return [i for i in range(B + 1) if s[i]]


# ----------------------------------------------------------------------- box search

def box_search(target, gens, ranges, D):
    """Exponents x with prod gens[i]^x[i] = target, where every vector of the box
    prod [0, ranges[i]) is covered (a returned x may overshoot one coordinate).
    Uses O(sqrt(prod ranges)) compositions.  Returns None if the box holds no solution."""
    total = 1
    for r in ranges:
        total *= r
    S = isqrt(total) + 1
    pre, j = 1, 0
    while j < len(ranges) - 1 and pre * ranges[j] <= S:
        pre *= ranges[j]
        j += 1
    a = min(ranges[j], -(-S // pre))                       # ceil(S / pre), at most ranges[j]
    one = identity(D)
    baby = [(one, ())]
    for i in range(j):                                     # full coordinates below j
        nxt = []
        for el, ex in baby:
            for t in range(ranges[i]):
                nxt.append((el, ex + (t,)))
                el = compose(el, gens[i], D)
        baby = nxt
    nxt = []
    for el, ex in baby:                                    # coordinate j, steps 0 .. a-1
        for t in range(a):
            nxt.append((el, ex + (t,)))
            el = compose(el, gens[j], D)
    table = {}
    for el, ex in nxt:
        table.setdefault(el, ex)
    giant = [(one, ())]
    for i in range(len(ranges) - 1, j, -1):                # full coordinates above j
        nxt = []
        for el, ex in giant:
            for t in range(ranges[i]):
                nxt.append((el, (t,) + ex))
                el = compose(el, gens[i], D)
        giant = nxt
    step = power(gens[j], a, D)
    ny = -(-ranges[j] // a)
    for el, ex in giant:
        cur = compose(target, inverse(el), D)              # target / (giant part)
        back = inverse(step)
        for y in range(ny):
            if cur in table:
                bx = table[cur]
                return bx[:j] + (bx[j] + a * y,) + ex
            cur = compose(cur, back, D)
    return None


# ----------------------------------------------------------------------- factoring

def factor(m):
    """Prime factors with multiplicity: trial division up to max(m^(1/3), 50), then Lehman's
    method for a cofactor with at most two prime factors."""
    out = []
    B = 50
    while B * B * B < m:
        B += 1
    p = 2
    while p <= B and p * p <= m:
        while m % p == 0:
            out.append(p)
            m //= p
        p += 1 if p == 2 else 2
    if m == 1:
        return out
    if m < B * B:                                           # no factor <= B and m < B^2: prime
        return out + [m]
    r = isqrt(m)
    if r * r == m:
        return out + [r, r]
    k = 1
    while k * k * k <= m:                                  # Lehman: m = p q with p, q > m^(1/3)
        lo = isqrt(4 * k * m - 1) + 1
        hi = lo + isqrt(isqrt(m)) // (4 * isqrt(k)) + 2
        for x in range(lo, hi + 1):
            y2 = x * x - 4 * k * m
            y = isqrt(y2)
            if y * y == y2:
                g = gcd(x + y, m)
                if 1 < g < m:
                    return out + sorted([g, m // g])
        k += 1
    return out + [m]


# -------------------------------------------------------------------- class number

def euler_estimate(d, P):
    D = -d
    val = sqrt(d) / pi
    for q in primes_upto(P):
        val /= 1 - kronecker(D, q) / q
    return val


def eps_bound(P, d, C):
    return C * log(d * P) ** 2 / (sqrt(P) * log(P))


def eps_empirical(P, d):
    return 4.0 / sqrt(P)


def class_number(d, eps_fn=eps_empirical, P=None, info=None):
    """h(-d) for a fundamental discriminant -d < -4, assuming |log(h/h~(P))| <= eps_fn(P, d)."""
    D = -d
    if P is None:
        P = max(10, int(round(d ** 0.2)))
    ht = euler_estimate(d, P)
    eps = eps_fn(P, d)
    lo = max(1, ceil(ht * exp(-eps)))
    hi = floor(ht * exp(eps))
    width = hi - lo + 1
    gens, rel, H = [], [], 1
    tried = 0
    q = 1
    small = primes_upto(min(max(100, isqrt(d // 3) + 2), 300000))
    for q in small:
        if 3 * q * q > d:
            break                                          # all forms with a <= sqrt(d/3) are in H
        if kronecker(D, q) == -1:
            continue
        f = prime_form(D, q)
        tried += 1
        m_lo = -(-lo // H)
        m_hi = hi // H
        if m_hi < m_lo:
            raise ArithmeticError("no multiple of |H| in the interval: the analytic bound fails")
        sol = box_search(power(f, -m_lo, D), [f] + [inverse(g) for g in gens], [m_hi - m_lo + 1] + rel, D)
        if sol is None:
            raise ArithmeticError("no relation found: the analytic bound fails")
        e = m_lo + sol[0]                                  # f^e lies in H; e >= 1 since lo >= 1
        for r in factor(e):
            if e % r == 0:
                y = power(f, e // r, D)
                if (box_search(y, gens, rel, D) is not None) if gens else (y == identity(D)):
                    e //= r
        if e > 1:
            gens.append(f)
            rel.append(e)
            H *= e
        if H > width:
            if info is not None:
                info.update(P=P, ht=ht, eps=eps, lo=lo, hi=hi, H=H, rel=list(rel), tried=tried, last_q=q)
            return H * (hi // H)
    if info is not None:
        info.update(P=P, ht=ht, eps=eps, lo=lo, hi=hi, H=H, rel=list(rel), tried=tried, last_q=q, full=True)
    return H


# ----------------------------------------------------------------- brute force (tests)

def class_number_bruteforce(d):
    """Number of reduced forms of discriminant -d (fundamental)."""
    h = 0
    b = d % 2
    while 3 * b * b <= d:
        n = (b * b + d) // 4
        a = max(b, 1)
        while a * a <= n:
            if n % a == 0:
                c = n // a
                h += 1 if (b == 0 or a == b or a == c) else 2
            a += 1
        b += 2
    return h


def is_fundamental(d):
    """Is -d a fundamental discriminant?"""
    def squarefree(m):
        p = 2
        while p * p <= m:
            if m % (p * p) == 0:
                return False
            p += 1
        return True
    if d % 4 == 3:
        return squarefree(d)
    if d % 4 == 0:
        m = d // 4
        return m % 4 in (1, 2) and squarefree(m)
    return False
