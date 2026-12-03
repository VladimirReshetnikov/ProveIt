#!/usr/bin/env python3
"""
Checks for "Class numbers of imaginary quadratic fields from one Dirichlet L-function".

Usage:  python3 verify.py [--quick]

Check 1  form arithmetic: known class numbers by brute force; group axioms on samples
Check 2  class_number against brute force for every fundamental discriminant in a range
Check 3  class_number against brute force for random discriminants up to 10^8
Check 4  large discriminants: f^h = 1 for many prime forms, independence of P and C
Check 5  the counting lemma: products of k split primes give distinct reduced forms
Check 6  number of compositions against d^(1/5)

Standard library only.
"""
import math, random, sys, time
import classnum as K

QUICK = "--quick" in sys.argv
FAIL = []
rng = random.Random(20261202)


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        if len(FAIL) <= 5:
            print("   FAILED:", msg)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def random_prime(lo, hi):
    while True:
        p = rng.randrange(lo, hi) | 1
        if is_probable_prime(p):
            return p


def random_fundamental(lo, hi):
    """A random d in [lo, hi) with -d fundamental.  Above 10^9: a prime = 3 mod 4, or a
    product of three primes that is = 3 mod 4 (class group of 2-rank two)."""
    if hi <= 10**9:
        while True:
            d = rng.randrange(lo, hi)
            if K.is_fundamental(d):
                return d
    while True:
        if rng.random() < 0.5:
            d = random_prime(lo, hi)
        else:
            r = round(lo ** (1 / 3))
            d = random_prime(r, 2 * r) * random_prime(r // 2, r) * random_prime(r, 2 * r)
            if len({d}) != 1 or not (lo <= d < 4 * hi):
                continue
        if d % 4 == 3:
            return d


t0 = time.time()
print("Check 1: form arithmetic")
known = {23: 3, 47: 5, 71: 7, 163: 1, 164: 8, 239: 15, 1423: 9, 3299: 27, 5923: 7}
for d, h in known.items():
    check(K.is_fundamental(d) and K.class_number_bruteforce(d) == h, f"brute force h(-{d})")
for d in (3299, 104723, 1000003 * 4 if K.is_fundamental(4 * 1000003) else 4000004 + 8):
    if not K.is_fundamental(d):
        continue
    D = -d
    ps = [q for q in K.primes_upto(200) if K.kronecker(D, q) == 1]
    f, g, k = (K.prime_form(D, q) for q in ps[:3])
    check(K.compose(K.compose(f, g, D), k, D) == K.compose(f, K.compose(g, k, D), D), "associativity")
    check(K.compose(f, K.inverse(f), D) == K.identity(D), "inverse")
    check(K.power(f, 37, D) == K.compose(K.power(f, 30, D), K.power(f, 7, D), D), "powers")
    for x in (f, g, k):
        check(x[1] ** 2 - 4 * x[0] * x[2] == D, "discriminant preserved")
for _ in range(2000):                      # factor() against trial division
    m = rng.randrange(1, 10**9) if rng.random() < 0.5 else rng.randrange(1, 3000)
    fs = K.factor(m)
    prod = 1
    for p in fs:
        prod *= p
    check(prod == m and all(p > 1 and all(p % t for t in range(2, int(p ** 0.5) + 1)) for p in fs),
          f"factor({m}) = {fs}")
print("   ok")

print("Check 2: every fundamental discriminant in a range")
top = 6000 if QUICK else 40000
cnt, worst = 0, 0.0
for d in range(7, top):
    if not K.is_fundamental(d):
        continue
    hb = K.class_number_bruteforce(d)
    info = {}
    try:
        h = K.class_number(d, info=info)
    except ArithmeticError as e:
        h = None
    check(h == hb, f"h(-{d}): got {h}, brute force {hb}")
    P = info.get("P", 10)
    worst = max(worst, abs(math.log(hb / K.euler_estimate(d, P))) * math.sqrt(P))
    cnt += 1
print(f"   {cnt} discriminants below {top} agree; largest sqrt(P) * |log(h/h~)| = {worst:.3f} (empirical bound uses 4)")

print("Check 3: random discriminants against brute force")
sizes = [(10**5, 10**6, 60), (10**6, 10**7, 30)] + ([] if QUICK else [(10**7, 10**8, 12)])
for lo, hi, reps in sizes:
    w = 0.0
    for _ in range(reps if not QUICK else reps // 3):
        d = random_fundamental(lo, hi)
        hb = K.class_number_bruteforce(d)
        info = {}
        h = K.class_number(d, info=info)
        check(h == hb, f"h(-{d}): got {h}, brute force {hb}")
        P = info["P"]
        w = max(w, abs(math.log(hb / info["ht"])) * math.sqrt(P))
    print(f"   d in [{lo}, {hi}): all agree; largest sqrt(P) * |log(h/h~)| = {w:.3f}")
    worst = max(worst, w)
check(worst < 4, "the empirical bound 4/sqrt(P) fails on the tested range")

print("Check 4: large discriminants (no brute force)")
for e in ((10, 12, 12) if QUICK else (10, 12, 12, 14, 14, 16, 16, 18)):
    d = random_fundamental(10**e, 2 * 10**e)
    D = -d
    info = {}
    h = K.class_number(d, info=info)
    ok = True
    for q in [q for q in K.primes_upto(400) if K.kronecker(D, q) != -1][:40]:
        ok &= K.power(K.prime_form(D, q), h, D) == K.identity(D)
    check(ok, f"f^h != 1 for d={d}")
    h2 = K.class_number(d, eps_fn=lambda P, d: 6.0 / math.sqrt(P))
    h3 = K.class_number(d, P=3 * info["P"])
    check(h == h2 == h3, f"result depends on parameters for d={d}")
    print(f"   d={d}: h={h}, interval width {info['hi']-info['lo']+1}, |H|={info['H']}, "
          f"relative orders {info['rel']}, prime forms used {info['tried']} (largest q={info['last_q']}), "
          f"sqrt(P)*|log(h/h~)| = {abs(math.log(h / info['ht'])) * math.sqrt(info['P']):.2f}")

print("Check 5: products of k split primes are distinct reduced forms")
for d in (random_fundamental(10**9, 2 * 10**9), random_fundamental(10**11, 2 * 10**11)):
    D = -d
    k = 3
    Y = int((math.sqrt(d) / 2) ** (1 / k))
    S = [q for q in K.primes_upto(Y) if K.kronecker(D, q) == 1]
    forms = {q: K.prime_form(D, q) for q in S}
    seen = set()
    import itertools
    for trip in itertools.combinations(S[:14], k):
        f = K.identity(D)
        for q in trip:
            f = K.compose(f, forms[q], D)
        check(f[0] == trip[0] * trip[1] * trip[2], "product of split primes is not reduced with a = q1 q2 q3")
        seen.add(f)
    n = math.comb(min(len(S), 14), k)
    check(len(seen) == n, "classes of products not distinct")
    print(f"   d={d}: Y={Y}, {len(S)} split primes; {n} triples give {len(seen)} distinct classes")

print("Check 6: compositions against d^(1/5)")
for e in ((10, 12, 14) if QUICK else (10, 12, 14, 16, 18, 20, 22)):
    tot, reps = 0, 4
    for _ in range(reps):
        d = random_fundamental(10**e, 2 * 10**e)
        K.OPS = 0
        K.class_number(d)
        tot += K.OPS
    avg = tot / reps
    print(f"   d ~ 10^{e}: {avg:10.0f} compositions, / d^(1/5) = {avg / 10 ** (e / 5):.1f}, / d^(1/4) = {avg / 10 ** (e / 4):.2f}")

print(f"\nelapsed {time.time()-t0:.1f}s;  failures: {len(FAIL)}")
sys.exit(1 if FAIL else 0)
