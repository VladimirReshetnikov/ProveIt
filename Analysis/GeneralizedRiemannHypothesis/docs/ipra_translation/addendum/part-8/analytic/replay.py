"""Exact checks for the Jacobi bounds, dyadic telescope and collar arithmetic."""
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from generate_gram import source

ROOT = Path(__file__).resolve().parent


def factor(n):
    fac = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            n //= p
            fac[p] = fac.get(p, 0) + 1
        p += 1
    if n > 1:
        fac[n] = 1
    return fac


def jacobi(a, b):
    # Binary reciprocity, independent of the square tables used below.
    assert b % 2 and b > 0
    a %= b
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                sign *= -1
        if a % 4 == b % 4 == 3:
            sign *= -1
        a, b = b % a, a
    return sign if b == 1 else 0


def gram_certificates():
    primes = [p for p in range(3, 130, 2) if factor(p) == {p: 1}]
    for p in primes:
        residues = {x*x % p for x in range(1, p)}
        row = [0] + [1 if i in residues else -1 for i in range(1, p)]
        assert row == [jacobi(k, p) for k in range(p)]
        for shift in range(p):
            s = sum(row[i]*row[(i+shift) % p] for i in range(p))
            assert s == (p-1 if shift == 0 else -1)
    return len(primes)


def split_mod(b):
    f, e = 1, 1
    for p, power in factor(b).items():
        if power % 2:
            f *= p
        else:
            e *= p
    return f, e


def all_intervals():
    checked = 0
    for b in range(3, 182, 2):
        f, e = split_mod(b)
        if f == 1:
            continue
        w = len(factor(e))
        cap2 = (4**w)*f*(f.bit_length())**2
        assert 4**w*f <= b
        vals = [jacobi(-v, b) for v in range(b)]
        assert sum(vals) == 0
        pref = [0]
        for x in vals+vals:
            pref.append(pref[-1]+x)
        for start in range(b):
            for stop in range(start, start+b+1):
                assert (pref[stop]-pref[start])**2 <= cap2
                checked += 1
    return checked


def dyadic_certificates():
    checked = 0
    for b in range(3, 67, 2):
        f, e = split_mod(b)
        if f != b:
            continue
        k = f.bit_length()-1
        D = 2**k
        vals = [jacobi(x, f) for x in range(f)]
        pref = [0]
        for v in vals*3:
            pref.append(pref[-1]+v)
        for a in range(f):
            for H in range(f//2+1):
                row = [pref[a+j+H]-pref[a+j] for j in range(D)]
                cpref = [0]
                for x in row:
                    cpref.append(cpref[-1]+x)
                smooth = [D//(2**j)*cpref[2**j] for j in range(k+1)]
                tel = [smooth[j]-smooth[j+1] for j in range(k)] + [smooth[-1]]
                assert all(t*t <= f*D*D for t in tel)
                assert sum(tel) == D*(pref[a+H]-pref[a])
                assert sum(abs(t) for t in tel)**2 <= (k+1)**2*f*D*D
                checked += 1
    return checked


def gram_expansion():
    # Gaussian-integer coefficient pairs; a separate source-independent test
    # of the finite second moment before Gaussian quadrature.
    checked = 0
    for nmax in [1,3,10,27]:
        coeff = [(n % 7-4, n % 5-3) for n in range(1,nmax+1)]
        odds = [n//(n & -n) for n in range(1,nmax+1)]
        for M in [1,4,16,27,63]:
            vals = [[jacobi(-v,b) for b in odds] for v in range(1,M+1)]
            exact = sum(sum(x*c[0] for x,c in zip(row,coeff))**2
                        +sum(x*c[1] for x,c in zip(row,coeff))**2
                        for row in vals)
            expanded, budget = 0, 0
            for i,(a,x) in enumerate(zip(odds,coeff)):
                for j,(b,y) in enumerate(zip(odds,coeff)):
                    c = a*b
                    J = sum(jacobi(-v,c) for v in range(1,M+1))
                    assert J == sum(row[i]*row[j] for row in vals)
                    expanded += J*(x[0]*y[0]+x[1]*y[1])
                    f, e = split_mod(c)
                    cap = M
                    if f > 1:
                        cap2 = (4**len(factor(e)))*f*f.bit_length()**2
                        assert J*J <= cap2
                        cap = min(cap,isqrt(cap2))
                    budget += abs(x[0]*y[0]+x[1]*y[1])*cap
            assert exact == expanded <= budget
            checked += 1
    return checked


def collar(q,H,near_axis):
    alpha = Fraction(1,2**24*q)
    tau = alpha/(256*(q+1))
    delta = tau if near_axis else Fraction(1)
    N = q*(2+2*H)
    h = 8+(N-1).bit_length()+(-(-delta.denominator//delta.numerator))
    K = 2**26*h**9
    C, M = 6*h, 8*h*h
    assert K >= 8*C*(4*M)**4
    assert Fraction(1,K) <= delta <= 1
    assert N <= 2**((N-1).bit_length())
    assert 2*delta*M >= 1
    if near_axis:
        assert delta/(2*K) <= alpha/2
    return K, 2*K/delta


if __name__ == "__main__":
    assert (ROOT/"LegendreGram.lean").read_text() == source([3,5,7])
    print(f"{gram_certificates()} complete prime autocorrelation tables")
    print(f"{all_intervals()} cyclic intervals for odd nonsquares through 181")
    print(f"{dyadic_certificates()} complete dyadic decompositions")
    print(f"{gram_expansion()} finite Jacobi second-moment expansions")
    for q,H in [(1,1),(5,3),(18480,4)]:
        for near_axis in [False, True]:
            k,m = collar(q,H,near_axis)
            assert m.denominator == 1
            print(f"q={q} H={H} {'all heights' if near_axis else '1<=|t|<=H'}: "
                  f"width >= 2^-{(k-1).bit_length()}, margin >= 2^-{(m.numerator-1).bit_length()}")
