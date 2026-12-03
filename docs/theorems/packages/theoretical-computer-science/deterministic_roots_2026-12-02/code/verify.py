#!/usr/bin/env python3
"""
Checks for "Deterministic square and cube roots modulo a prime in quasi-quadratic time".

Usage:  python3 verify.py [--quick]

Check 1  batch Legendre symbols (remainder tree + reciprocity) against Euler's criterion
Check 2  square roots: random primes, primes with large 2-adic valuation, non-residues
Check 3  Eisenstein factor and batch cubic residuosity against a^((p-1)/3) mod p
Check 4  cube roots: random primes, primes with large 3-adic valuation, non-cubes
Check 5  cost of the discrete logarithm in the Sylow subgroup: at most C e log e multiplications
Check 6  primes built so that every small prime is a residue: multiplication counts of the
         textbook search against the batch search
Check 7  multiplications modulo p per bit of p for random primes

Test primes above 2^64 are strong probable primes to 24 bases; the algorithms themselves
never test primality.  Only the standard library is used.
"""
import math
import random
import sys
import time

import roots as R

QUICK = "--quick" in sys.argv
FAIL = []
rng = random.Random(20261202)
SMALL = R.primes_upto(4000)


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAILED:", msg)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL[:60]:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL[:24]:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def random_prime(bits, cond=lambda p: True):
    while True:
        p = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if cond(p) and is_probable_prime(p):
            return p


def proth_like(ell, e, start=1):
    """A prime k * ell^e + 1 with k not divisible by ell."""
    k = start
    while True:
        if k % ell and is_probable_prime(k * ell ** e + 1):
            return k * ell ** e + 1
        k += 1


t0 = time.time()

# ------------------------------------------------------------------------------ Check 1
print("Check 1: batch Legendre symbols against Euler's criterion")
cnt = 0
for bits in (12, 20, 40, 64, 128, 256) + (() if QUICK else (512, 1024)):
    for _ in range(3 if QUICK else 8):
        p = random_prime(bits)
        ps = [a for a in R.primes_upto(600 if QUICK else 2000) if a != p]
        ch = R.quadratic_characters(p, ps)
        for a in ps:
            eu = pow(a, (p - 1) // 2, p)
            check((eu == 1) == (ch[a] == 1), f"Legendre symbol ({a}/{p})")
            cnt += 1
        z = R.least_quadratic_nonresidue(p)
        check(all(ch[a] == 1 for a in ps if a < z) and pow(z, (p - 1) // 2, p) == p - 1,
              f"least non-residue of {p}")
print(f"   {cnt} symbols agree")

# ------------------------------------------------------------------------------ Check 2
print("Check 2: square roots")
cnt = nonres = 0
plist = [random_prime(b) for b in (8, 16, 32, 64, 128, 256) for _ in range(4)]
plist += [3, 5, 7, 13, 17, 97, 193, 257, 65537, 12289]
plist += [proth_like(2, e, rng.randrange(1, 50)) for e in ((20, 64, 150) if QUICK else (20, 64, 150, 400, 1000))]
for p in plist:
    for _ in range(6 if QUICK else 20):
        a = rng.randrange(p)
        r = R.sqrt_mod(a, p)
        qr = a == 0 or pow(a, (p - 1) // 2, p) == 1
        if r is None:
            nonres += 1
            check(not qr, f"sqrt_mod returned None for a residue mod {p}")
        else:
            check(r * r % p == a, f"wrong square root mod {p}")
        cnt += 1
print(f"   {cnt} inputs, {nonres} non-residues reported, all consistent")

# ------------------------------------------------------------------------------ Check 3
print("Check 3: Eisenstein factor and batch cubic residuosity")
cnt = 0
for bits in (10, 16, 32, 64, 128, 256) + (() if QUICK else (512,)):
    for _ in range(3 if QUICK else 6):
        p = random_prime(bits, lambda q: q % 3 == 1)
        s = R.sqrt_mod(p - 3, p)
        x, y = R.eisenstein_factor(p, s)
        check(x * x - x * y + y * y == p and x % 3 == 2 and y % 3 == 0, f"Eisenstein factor of {p}")
        B = 400 if QUICK else 1500
        ps = [a for a in R.primes_upto(B) if a not in (3, p)]
        res = R.cubic_residuosity(x, y, ps, R.cube_roots_of_unity(B))
        for a in ps:
            check(res[a] == (pow(a, (p - 1) // 3, p) == 1), f"cubic residuosity of {a} mod {p}")
            cnt += 1
        z = R.least_cubic_nonresidue(p, x, y)
        check(pow(z, (p - 1) // 3, p) != 1 and all(pow(a, (p - 1) // 3, p) == 1 for a in SMALL if a < z),
              f"least cubic non-residue of {p}")
print(f"   {cnt} residuosity decisions agree")

# ------------------------------------------------------------------------------ Check 4
print("Check 4: cube roots")
cnt = noncube = 0
plist = [random_prime(b, lambda q: q % 3 == 1) for b in (8, 16, 32, 64, 128, 256) for _ in range(4)]
plist += [random_prime(b, lambda q: q % 3 == 2) for b in (16, 64, 200)]
plist += [3, 7, 13, 19, 37, 109, 163, 487, 1459]
plist += [proth_like(3, e, rng.randrange(1, 50)) for e in ((12, 40, 90) if QUICK else (12, 40, 90, 250, 600))]
for p in plist:
    for _ in range(6 if QUICK else 20):
        c = rng.randrange(p)
        r = R.cbrt_mod(c, p)
        cube = c == 0 or p % 3 != 1 or pow(c, (p - 1) // 3, p) == 1
        if r is None:
            noncube += 1
            check(not cube, f"cbrt_mod returned None for a cube mod {p}")
        else:
            check(pow(r, 3, p) == c, f"wrong cube root mod {p}")
        cnt += 1
print(f"   {cnt} inputs, {noncube} non-cubes reported, all consistent")

# ------------------------------------------------------------------------------ Check 5
print("Check 5: discrete logarithm in the Sylow subgroup, multiplications / (e log2 e)")
for ell, es in ((2, (64, 256, 1024) if QUICK else (64, 256, 1024, 4096)),
                (3, (40, 160, 640) if QUICK else (40, 160, 640, 2000))):
    for e in es:
        p = proth_like(ell, e)
        if ell == 2:
            z = R.least_quadratic_nonresidue(p)
        else:
            z = next(a for a in SMALL if pow(a, (p - 1) // 3, p) != 1)
        d = (p - 1) // ell ** e
        g = pow(z, d, p)
        k = rng.randrange(ell ** e)
        h = pow(g, k, p)
        R.reset()
        kk = R.sylow_dlog(h, g, e, ell, p)
        m = R.MULS
        check(kk == k, f"discrete logarithm wrong (ell={ell}, e={e})")
        ratio = m / (e * math.log2(e))
        print(f"   ell={ell}, e={e:5d}: {m:8d} multiplications, ratio {ratio:.2f}")
        check(ratio < (2.5 if ell == 2 else 5.0), "discrete logarithm cost above C e log e")

# ------------------------------------------------------------------------------ Check 6
print("Check 6: primes for which all small primes are residues")
print("   quadratic: p = 1 + 8*m*(product of odd primes <= q)")
for q in ((50, 100) if QUICK else (50, 100, 200, 400)):
    Q = 8
    for a in R.primes_upto(q)[1:]:
        Q *= a
    m = 1
    while not is_probable_prime(1 + m * Q):
        m += 1
    p = 1 + m * Q
    n = p.bit_length()
    R.reset()
    z = next(a for a in SMALL if R.powmod(a, (p - 1) // 2, p) != 1)       # textbook: Euler's criterion
    base = R.MULS
    R.reset()
    z2 = R.least_quadratic_nonresidue(p)
    a_ = rng.randrange(1, p)
    a_ = a_ * a_ % p
    r = R.sqrt_mod(a_, p, z2)
    ours = R.MULS
    check(z == z2 and r * r % p == a_, "adversarial quadratic prime")
    nsym = len([a for a in SMALL if a <= z])
    print(f"   q={q:4d}: p has {n:4d} bits, least non-residue {z:4d}; textbook search {base:8d} mults "
          f"(or {nsym} symbols by gcd); batch search 0 mults; whole square root {ours:6d} mults")
print("   cubic: p = N(pi), pi = -1 + 9*(product of primes <= q, except 3)*(u + v*omega)")
for q in ((30, 60) if QUICK else (30, 60, 120, 240)):
    Q = 9
    for a in R.primes_upto(q):
        if a != 3:
            Q *= a
    found = None
    for s in range(2, 400):
        for u in range(1, s):
            v = s - u
            x, y = -1 + Q * u, Q * v
            p = x * x - x * y + y * y
            if is_probable_prime(p):
                found = (p, x, y)
                break
        if found:
            break
    p, x, y = found
    n = p.bit_length()
    R.reset()
    z = next(a for a in SMALL if R.powmod(a, (p - 1) // 3, p) != 1)       # textbook search
    base = R.MULS
    R.reset()
    c = pow(rng.randrange(1, p), 3, p)
    r = R.cbrt_mod(c, p)
    ours = R.MULS
    check(pow(r, 3, p) == c and z > q, "adversarial cubic prime")
    print(f"   q={q:4d}: p has {n:4d} bits, least cubic non-residue {z:4d}; textbook search {base:8d} mults; "
          f"whole cube root with batch search {ours:6d} mults; ratio {base/ours:.1f}")

# ------------------------------------------------------------------------------ Check 7
print("Check 7: multiplications modulo p per bit (random primes; average over inputs)")
for bits in ((64, 256, 1024) if QUICK else (64, 256, 1024, 2048, 4096)):
    p = random_prime(bits, lambda q: q % 12 == 1)
    R.reset()
    reps = 5
    for _ in range(reps):
        a = pow(rng.randrange(1, p), 2, p)
        r = R.sqrt_mod(a, p)
        check(r * r % p == a, "square root in Check 7")
    ms = R.MULS / reps
    R.reset()
    for _ in range(reps):
        c = pow(rng.randrange(1, p), 3, p)
        r = R.cbrt_mod(c, p)
        check(pow(r, 3, p) == c, "cube root in Check 7")
    mc = R.MULS / reps
    print(f"   {bits:5d} bits: square root {ms/bits:.2f} mults/bit, cube root {mc/bits:.2f} mults/bit")
    check(ms / bits < 6 and mc / bits < 12, "multiplication count not linear in the bit length")

print(f"\nelapsed {time.time()-t0:.1f}s;  failures: {len(FAIL)}")
sys.exit(1 if FAIL else 0)
