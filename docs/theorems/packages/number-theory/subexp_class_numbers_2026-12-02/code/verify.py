"""
Checks for subexp.py.  Run:  python3 verify.py [--quick]

Check 1  linear algebra and the sign rule: lattice index against the gcd of minors; every
         smooth reduced form equals the product given by its signed exponent vector
Check 2  every fundamental discriminant in a range, against the count of reduced forms
Check 3  random discriminants of growing size, against the count of reduced forms or the
         baby-step giant-step algorithm of classnum.py
Check 4  a factor base that generates a proper subgroup still gives h
Check 5  the escape lemma: relations fall in a fixed sublattice of prime index with
         frequency about 1/p, below the proved bound 3/5
Check 6  the quantities of the analysis: lower bound, interval, relations, trials

Standard library only.
"""
import itertools, math, random, sys, time
import classnum as K
import subexp as S

QUICK = "--quick" in sys.argv
_print = print


def print(*a, **kw):          # flush, so that a long run can be followed
    _print(*a, **kw, flush=True)
FAIL = []
rng = random.Random(20261203)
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


def gcd_of_minors(rows, k):
    g = 0
    for sel in itertools.combinations(range(len(rows)), k):
        g = math.gcd(g, abs(S.bareiss_det([rows[i] for i in sel])))
    return g


print("Check 1: linear algebra and the sign rule")
cnt = 0
for k in (1, 2, 3, 4):
    for _ in range(60 if QUICK else 200):
        rows = [[rng.randrange(-9, 10) for _ in range(k)] for _ in range(k + 2)]
        want = gcd_of_minors(rows, k)
        lat = S.RelationLattice(k)
        for r in rows:
            lat.add(r)
        got = lat.index()
        check((got or 0) == want, f"lattice index {got} != gcd of minors {want}")
        if want:
            rows2 = [[rng.randrange(-9, 10) for _ in range(k)] for _ in range(2)]
            for r in rows2:
                lat.add(r)
            check(lat.index() == gcd_of_minors(rows + rows2, k), "incremental lattice index")
        cnt += 1
smooth = total = 0
for d in (1007, 5923, 40003, 1000003, 12345679 * 8 + 7, 100000007, 10000000019):
    if not K.is_fundamental(d):
        continue
    D = -d
    base = S.factor_base(d, 60)
    forms = [f for _, _, f, _ in base]
    for _ in range(40 if QUICK else 150):
        e = [rng.randrange(32 * len(base) * d) for _ in base]
        f = S.phi(e, forms, D)
        total += 1
        v = S.smooth_vector(f, base)
        if v is not None:
            smooth += 1
            check(S.phi_signed(v, forms, D) == f, f"sign rule fails for d={d}")
print(f"   {cnt} lattices agree with the gcd of minors; {smooth} smooth forms out of {total} "
      f"equal the product of their prime forms")

print("Check 2: every fundamental discriminant in a range")
lo2, hi2 = (300, 800) if QUICK else (300, 3000)
n = cert = wrong_uncert = none = 0
for d in range(lo2, hi2):
    if not K.is_fundamental(d):
        continue
    info = {}
    h = S.class_number_subexp(d, info=info, rng=random.Random(d), P_cap=1 << 19)
    ref = K.class_number_bruteforce(d)
    n += 1
    if h is None:
        none += 1
    elif info["certified"]:
        cert += 1
        check(h == ref, f"certified answer wrong for d={d}: {h} != {ref}")
    elif h != ref:
        wrong_uncert += 1
print(f"   {n} discriminants in [{lo2}, {hi2}): {cert} certified answers, all correct; "
      f"{n - cert - none} uncertified answers ({wrong_uncert} wrong); {none} without an answer")

print("Check 3: random discriminants")
plan = [(10**5, 10**6, 30), (10**7, 10**8, 10), (10**9, 10**10, 8), (10**11, 10**12, 4)]
if not QUICK:
    plan.append((10**12, 10**13, 3))
else:
    plan = [(10**5, 10**6, 8), (10**7, 10**8, 3), (10**9, 10**10, 2)]
for lo, hi, reps in plan:
    ok = certs = 0
    for _ in range(reps):
        d = random_fundamental(lo, hi)
        info = {}
        h = S.class_number_subexp(d, info=info, rng=random.Random(d))
        ref = K.class_number_bruteforce(d) if d < 10**8 else K.class_number(d)
        good = h == ref
        if good and d >= 10**8:
            D = -d
            good = all(K.power(K.prime_form(D, q), h, D) == K.identity(D)
                       for q in [q for q in K.primes_upto(300) if K.kronecker(D, q) != -1][:30])
        check(good, f"d={d}: {h} != {ref}")
        ok += good
        certs += bool(info.get("certified"))
    how = "count of reduced forms" if hi <= 10**8 else "baby-step giant-step, and f^h = 1"
    print(f"   d in [{lo}, {hi}): {ok}/{reps} agree with the {how}; {certs} certified")

print("Check 4: a factor base that generates a proper subgroup")
found = 0
tries = 0
while found < (3 if QUICK else 8) and tries < 4000:
    tries += 1
    d = random_fundamental(10**5, 10**7)
    D = -d
    ref = K.class_number_bruteforce(d)
    q = next(q for q in K.primes_upto(200) if K.kronecker(D, q) == 1)
    par = S.params_for(d, [q], 1 << 16)
    info = {}
    h = S.class_number_subexp(d, params=par, info=info, rng=random.Random(d))
    if h is None:
        continue
    sub = info["index"]
    if sub == ref or sub <= info["width"]:
        continue                      # H is everything, or too small for the rule to apply
    found += 1
    check(h == ref, f"proper subgroup: d={d}, got {h}, want {ref}")
    if found <= 3:
        print(f"   d={d}: base {{{q}}}, |H|={sub}, index {ref // sub}, interval width "
              f"{info['width']}, output {h}, h={ref}")
print(f"   {found} cases with |H| < h and |H| > w: the output is h in all of them")

print("Check 5: the escape lemma")
for d, Y in ((1000003, 60), (100000007, 60)) if QUICK else ((1000003, 60), (100000007, 60), (10000000019, 40)):
    D = -d
    base = S.factor_base(d, Y)
    k = len(base)
    forms = [f for _, _, f, _ in base]
    B = 32 * k * d
    stats = {"trials": 0}
    rels = [S.random_relation(base, forms, D, B, rng, stats) for _ in range(300 if QUICK else 1200)]
    lat = S.RelationLattice(k)
    for r in rels[:4 * k + 20]:
        lat.add(r)
    idx = lat.index()
    T = lat.basis
    coords = []
    for r in rels:
        r = r[:]
        c = []
        for j in range(k):
            qj, rem = divmod(r[j], T[j][j])
            check(rem == 0, "relation outside the lattice of the first relations")
            c.append(qj)
            if qj:
                r = [x - qj * y for x, y in zip(r, T[j])]
        coords.append(c)
    worst = {}
    for p in (2, 3, 5):
        w_max = 0.0
        for _ in range(40):
            w = [rng.randrange(p) for _ in range(k)]
            if not any(w):
                continue
            inside = sum(1 for c in coords if sum(x * y for x, y in zip(c, w)) % p == 0)
            w_max = max(w_max, inside / len(coords))
        worst[p] = w_max
        # proved bound 3/5 for the probability; allow three standard deviations of sampling
        check(w_max < 0.6 + 1.5 / math.sqrt(len(coords)), f"escape lemma violated for p={p}")
    print(f"   d={d}: k={k}, lattice index {idx}; largest frequency in a sublattice of index "
          + ", ".join(f"{p}: {worst[p]:.3f}" for p in worst))

print("Check 6: the quantities of the analysis")
print("   columns: d, k, LB, w, P, relations, bound on their expected number, trials per relation,")
print("            bound 2h/LB on their expected number, compositions")
for e in ((6, 8, 10) if QUICK else (6, 8, 10, 11, 12, 13)):
    d = random_fundamental(10**e, 2 * 10**e)
    info = {}
    K.OPS = 0
    h = S.class_number_subexp(d, info=info, rng=random.Random(d))
    k, B = info["k"], info["B"]
    bound = 2.5 * k * (1 + math.log2(2 * B * math.sqrt(k)))
    check(info["relations"] <= bound, "more relations than the expected-value bound")
    print(f"   {d:>14} {k:>4} {info['LB']:>7} {info['width']:>7} {info['P']:>9} {info['relations']:>10} "
          f"{bound:>6.0f} {info['trials'] / info['relations']:>6.1f} {2 * h / info['LB']:>6.0f} {K.OPS:>10}")
    check(info["certified"], f"d={d} not certified")

print(f"\nelapsed {time.time()-t0:.1f}s;  failures: {len(FAIL)}")
sys.exit(1 if FAIL else 0)
