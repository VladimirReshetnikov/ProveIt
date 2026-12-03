"""
Checks for classgroup.py (version with genus theory, certificates and relations among
given classes).  Run:  python3 verify.py [--quick]

Check 1  genus theory: the map from classes of order at most 2 to sets of ramified primes
Check 2  class groups against brute force, every fundamental discriminant in a range
Check 3  discriminants with many prime factors: the 2-part without enumeration
Check 4  certificates: accepted when right, rejected when tampered with
Check 5  orders, discrete logarithms and relations among given classes, small d
Check 6  the same for larger d, verified directly

Standard library only.
"""
import itertools, math, random, sys, time
import classnum as K
import subexp as S
import classgroup as G

QUICK = "--quick" in sys.argv
_print = print


def print(*a, **kw):
    _print(*a, **kw, flush=True)


FAIL = []
rng = random.Random(20261206)
t0 = time.time()


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        if len(FAIL) <= 5:
            print("   FAILED:", msg)


def random_fundamental(lo, hi):
    while True:
        d = rng.randrange(lo, hi)
        if K.is_fundamental(d):
            return d


def closure(gens, D):
    seen = {K.identity(D)}
    frontier = [K.identity(D)]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = K.compose(x, g, D)
                if y not in seen:
                    seen.add(y)
                    nxt.append(y)
        frontier = nxt
    return seen


def random_class(d, nprimes=6):
    D = -d
    f = K.identity(D)
    for q in [q for q in K.primes_upto(200) if K.kronecker(D, q) == 1][:nprimes]:
        f = K.compose(f, K.power(K.prime_form(D, q), rng.randrange(1, 10**6), D), D)
    return f


print("Check 1: genus theory")
n1 = pairs = deps = 0
for d in range(300, 2000 if QUICK else 6000):
    if not K.is_fundamental(d):
        continue
    D = -d
    ident = K.identity(D)
    ps = G.discriminant_primes(d)
    s0 = G.genus_relation(d, ps)
    amb = [f for f in G.reduced_forms(d) if K.compose(f, f, D) == ident]
    check(len(amb) == 2 ** (len(ps) - 1), f"d={d}: {len(amb)} classes of order <= 2, {len(ps)} primes")
    vec = {f: G.genus_vector(f, d, ps) for f in amb}
    canon = {f: min(v, v ^ s0) for f, v in vec.items()}
    check(len(set(canon.values())) == len(amb), f"d={d}: genus vectors not injective")
    check(canon[ident] == 0, f"d={d}: identity has a non-zero vector")
    for _ in range(10):
        x, y = rng.choice(amb), rng.choice(amb)
        z = K.compose(x, y, D)
        v = vec[x] ^ vec[y]
        check(canon[z] == min(v, v ^ s0), f"d={d}: genus vectors not additive")
        pairs += 1
    for _ in range(4):
        zs = [rng.choice(amb) for _ in range(rng.randrange(1, 5))]
        dep = G.two_torsion_dependence(zs, d, ps)
        ref = G.torsion_dependence(zs, 2, D)
        check((dep is None) == (ref is None), f"d={d}: linear algebra and enumeration disagree")
        if dep is not None:
            x = ident
            for c, z in zip(dep, zs):
                if c:
                    x = K.compose(x, z, D)
            check(x == ident and any(dep), f"d={d}: reported dependence is not one")
        deps += 1
    n1 += 1
print(f"   {n1} discriminants: 2^(t-1) classes of order <= 2, vectors injective modulo S_0, "
      f"additive on {pairs} pairs; dependence test equals enumeration on {deps} samples")

print("Check 2: class groups against brute force")
lo2, hi2 = (300, 1200) if QUICK else (300, 6000)
n = noncyc = 0
for d in range(lo2, hi2):
    if not K.is_fundamental(d):
        continue
    ref = G.brute_force_class_group(d)
    href = len(G.reduced_forms(d))
    inv, gens = G.class_group(d, h=href, rng=random.Random(d), start_primes=K.primes_upto(S.default_Y(d)))
    check(inv == ref, f"d={d}: {inv} != {ref}")
    n += 1
    noncyc += len(inv) > 1
for d in (3299, 4027, 11199, 12451, 63499, 3321607):
    inv, gens = G.class_group(d, rng=random.Random(d))
    check(inv == G.brute_force_class_group(d), f"d={d}: odd rank example wrong")
print(f"   {n} discriminants in [{lo2}, {hi2}) and six examples of odd rank >= 2: invariants equal brute force; "
      f"{noncyc} groups not cyclic")

print("Check 3: many prime factors")
print("   columns: d; prime factors; invariants; products tested with genus theory / with enumeration")
odd = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
cases = [(odd[:6], 8), (odd[:7], 1), (odd[:8], 1), (odd[:10], 1), (odd[:11], 1)]
if QUICK:
    cases = cases[:3]
for pl, mult in cases:
    m = math.prod(pl)
    d = mult * m if mult == 8 else (m if m % 4 == 3 else 4 * m)
    check(K.is_fundamental(d) if d < 10**9 else True, f"d={d} not fundamental")
    i1, i2 = {}, {}
    inv, gens = G.class_group(d, rng=random.Random(d), info=i1)
    inv2, _ = G.class_group(d, rng=random.Random(d), info=i2, genus=False)
    cert = dict(d_primes=G.discriminant_primes(d), invariants=inv, generators=gens,
                invariant_primes=sorted(set(l for x in inv for l in K.factor(x))))
    ok = inv == inv2 and G.verify_certificate(d, cert)
    if d < 3 * 10**7:
        ok = ok and inv == G.brute_force_class_group(d)
    else:
        ok = ok and math.prod(inv) == K.class_number(d)
    check(ok, f"d={d}: {inv}")
    print(f"   {d:>16}  {len(G.discriminant_primes(d)):>2}  {str(inv):<40} {i1['tests']:>5} / {i2['tests']:>5}")

print("Check 4: certificates")
acc = rej = total = 0
Ps = set()
sample = [d for d in range(300, 6000) if K.is_fundamental(d)]
sample = rng.sample(sample, 60 if QUICK else 300)
sample += [random_fundamental(10**e, 2 * 10**e) for e in ((7, 9) if QUICK else (7, 8, 9, 10, 11, 12, 13)) for _ in range(2)]
for d in sample:
    D = -d
    cert = G.make_certificate(d, rng=random.Random(d))
    info = {}
    good = G.verify_certificate(d, cert, info=info)
    href = K.class_number_bruteforce(d) if d < 10**8 else K.class_number(d)
    check(good and info["N"] == href, f"d={d}: correct certificate rejected or wrong order")
    acc += good
    Ps.add(info["P"])
    inv, gens = cert["invariants"], cert["generators"]
    bad = []
    p = K.factor(inv[-1])[0] if inv else None
    if inv and inv[-1] // p >= 2 and all((inv[-1] // p) % x == 0 for x in inv[:-1]):
        bad.append(dict(cert, invariants=inv[:-1] + [inv[-1] // p],            # subgroup of index p
                        generators=gens[:-1] + [K.power(gens[-1], p, D)]))
    if len(inv) >= 2:
        bad.append(dict(cert, generators=[K.power(gens[-1], inv[-1] // inv[0], D)] + gens[1:]))   # dependent
    if inv:
        bad.append(dict(cert, invariants=inv[:-1] + [2 * inv[-1]],             # order doubled
                        invariant_primes=sorted(set(cert["invariant_primes"]) | {2})))
        g = gens[-1]
        bad.append(dict(cert, generators=gens[:-1] + [(g[0], g[1], g[2] + 1)]))  # not a form
    for b in bad:
        b["invariant_primes"] = sorted(set(l for x in b["invariants"] for l in K.factor(x)))
        total += 1
        rej += not G.verify_certificate(d, b)
check(rej == total, f"only {rej} of {total} tampered certificates rejected")
print(f"   {acc}/{len(sample)} correct certificates accepted; {rej}/{total} tampered certificates rejected; "
      f"Euler product length used by the verifier: {sorted(Ps)}")

print("Check 5: orders, discrete logarithms, relations (small d, brute force)")
n5 = member = nonmember = 0
for _ in range(15 if QUICK else 70):
    d = random_fundamental(10**4, 10**6)
    D = -d
    ident = K.identity(D)
    forms = G.reduced_forms(d)
    f = rng.choice(forms)
    sub = closure([f], D)
    check(G.element_order(d, f, rng=random.Random(d)) == len(sub), f"d={d}: wrong order")
    x = rng.randrange(len(sub))
    g = K.power(f, x, D)
    check(G.discrete_log(d, f, g, rng=random.Random(d + 1)) == x, f"d={d}: wrong logarithm")
    g2 = rng.choice(forms)
    got = G.discrete_log(d, f, g2, rng=random.Random(d + 2))
    if g2 in sub:
        member += 1
        check(got is not None and K.power(f, got, D) == g2, f"d={d}: member not recognised")
    else:
        nonmember += 1
        check(got is None, f"d={d}: non-member given a logarithm")
    us = [rng.choice(forms) for _ in range(3)]
    T = G.relations_among(d, us, rng=random.Random(d + 3))
    idx = math.prod(T[i][i] for i in range(3))
    good = idx == len(closure(us, D))
    for row in T:
        y = ident
        for e, u in zip(row, us):
            y = K.compose(y, K.power(u, e % idx, D), D)
        good = good and y == ident
    check(good, f"d={d}: relation lattice of three classes wrong")
    n5 += 1
print(f"   {n5} discriminants: orders, logarithms and relation lattices of three classes equal brute force; "
      f"membership decided correctly ({member} members, {nonmember} non-members)")

print("Check 6: orders and discrete logarithms, larger d")
print("   columns: d; order of a class; logarithm recovered; factor base; relations; trials")
for e in ((9, 11) if QUICK else (9, 10, 11, 12, 13)):
    d = random_fundamental(10**e, 2 * 10**e)
    D = -d
    ident = K.identity(D)
    f = random_class(d)
    info = {}
    n = G.element_order(d, f, rng=random.Random(d), info=info)
    good = K.power(f, n, D) == ident and all(K.power(f, n // l, D) != ident for l in set(K.factor(n)))
    x = rng.randrange(n)
    got = G.discrete_log(d, f, K.power(f, x, D), rng=random.Random(d + 1))
    check(good and got == x, f"d={d}: order {n} or logarithm wrong")
    print(f"   {d:>15}  {n:>9}  {str(got == x):<5}  {info['k']:>3}  {info['relations']:>4}  {info['trials']:>6}")

print(f"\nelapsed {time.time()-t0:.1f}s;  failures: {len(FAIL)}")
sys.exit(1 if FAIL else 0)
