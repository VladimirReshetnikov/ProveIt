"""
Checks for subexp.py (version with the knapsack bound).  Run:  python3 verify.py [--quick]

Check 1  the knapsack bound is at most the exact number of smooth reduced forms, which is
         at most h; the forms counted are distinct reduced forms
Check 2  the pigeonhole lemma on random sets of primes
Check 3  every fundamental discriminant in a range, against the count of reduced forms
Check 4  random discriminants of growing size, against the count of reduced forms or the
         baby-step giant-step algorithm of classnum.py
Check 5  the two lower bounds and the parameters they lead to
Check 6  the size of the knapsack bound against u log u for large d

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
rng = random.Random(20261204)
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


def is_probable_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    t, s = n - 1, 0
    while t % 2 == 0:
        t //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, t, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


print("Check 1: the knapsack bound")
n1 = 0
worst = 1.0
for d in range(300, 3000 if QUICK else 12000):
    if not K.is_fundamental(d):
        continue
    base = S.factor_base(d, math.isqrt(d) // 2 + 1)
    split = [q for q, _, _, s in base if s == 1]
    lb = S.smooth_lower_bound(d, split)
    ex = S.smooth_count_exact(d, split)
    h = K.class_number_bruteforce(d)
    check(lb <= ex <= h, f"d={d}: knapsack {lb}, exact {ex}, h {h}")
    worst = min(worst, lb / ex)
    n1 += 1
print(f"   {n1} discriminants below {3000 if QUICK else 12000}, all split primes below sqrt(d)/2: "
      f"knapsack <= exact <= h; least knapsack/exact = {worst:.3f}")
n1 = 0
worst = 1.0
for lo, hi, reps in ((10**6, 10**7, 20), (10**7, 10**8, 6 if QUICK else 12), (10**10, 10**12, 6 if QUICK else 20)):
    for _ in range(reps):
        d = random_fundamental(lo, hi)
        Y = rng.choice((60, 200, 700))
        base = S.factor_base(d, Y)
        split = [q for q, _, _, s in base if s == 1]
        lb = S.smooth_lower_bound(d, split)
        ex = S.smooth_count_exact(d, split)
        h = K.class_number_bruteforce(d) if d < 10**8 else K.class_number(d)
        check(lb <= ex <= h, f"d={d}: knapsack {lb}, exact {ex}, h {h}")
        worst = min(worst, lb / ex)
        n1 += 1
print(f"   {n1} random discriminants up to 10^12: knapsack <= exact <= h; least knapsack/exact = {worst:.3f}")
tot = 0
for d in (1050631, 149081935, 11796035739):
    D = -d
    base = S.factor_base(d, 60)
    sb = [b for b in base if b[3] == 1][:7]
    forms = [f for _, _, f, _ in sb]
    seen = set()
    for signs in itertools.product((-1, 0, 1), repeat=len(sb)):
        a = 1
        for (q, _, _, _), s in zip(sb, signs):
            if s:
                a *= q
        if 4 * a * a >= d:
            continue
        f = S.phi_signed(list(signs), forms, D)
        check(f[0] == a, f"d={d}: reduced form of a product has first coefficient {f[0]} != {a}")
        seen.add(f)
        tot += 1
    check(len(seen) == S.smooth_count_exact(d, [q for q, _, _, _ in sb]), f"d={d}: classes not distinct")
print(f"   {tot} signed products of split primes: reduced forms with first coefficient a, pairwise distinct")

print("Check 2: the pigeonhole lemma")
n2 = 0
slack = float("inf")
for _ in range(40 if QUICK else 200):
    Y = rng.choice((200, 1000, 5000))
    eta = rng.choice((0.2, 0.35, 0.5))
    pool = [q for q in K.primes_upto(Y) if q > Y ** (1 - eta) and rng.random() < 0.5]
    v = rng.choice((1, 2, 3))
    if len(pool) < v + 1 or math.comb(len(pool), v) > 200000:
        continue
    prods = sorted(math.prod(c) for c in itertools.combinations(pool, v))
    weighted = sum(2 ** v / p for p in prods)
    best = max((i + 1) * 2 ** v / p for i, p in enumerate(prods))     # max of F(s)/s
    bound = weighted / (1 + eta * v * math.log(Y))
    check(best >= bound * (1 - 1e-12), "pigeonhole lemma violated")
    slack = min(slack, best / bound)
    n2 += 1
print(f"   {n2} random pools: max F(s)/s >= bound in all; least ratio {slack:.2f}")

print("Check 3: every fundamental discriminant in a range")
lo3, hi3 = (300, 800) if QUICK else (300, 3000)
n = cert = wrong_uncert = none = 0
for d in range(lo3, hi3):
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
print(f"   {n} discriminants in [{lo3}, {hi3}): {cert} certified answers, all correct; "
      f"{n - cert - none} uncertified answers ({wrong_uncert} wrong); {none} without an answer")

print("Check 4: random discriminants")
plan = [(10**5, 10**6, 30), (10**7, 10**8, 10), (10**9, 10**10, 8), (10**11, 10**12, 6),
        (10**13, 10**14, 4), (10**14, 10**15, 3)]
if QUICK:
    plan = [(10**5, 10**6, 8), (10**7, 10**8, 3), (10**9, 10**10, 2), (10**11, 10**12, 1)]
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

print("Check 5: the two lower bounds and the parameters they lead to")
print("   columns: d; h; then for the binomial bound and for the knapsack bound: k, LB, P")
print("   (P = least power of two with w < LB, 'cap' if none up to 2^25); then, for the run")
print("   with the knapsack bound: relations, trials per relation, compositions")
for e in ((6, 8, 10) if QUICK else (6, 8, 10, 12, 13, 14)):
    d = random_fundamental(10**e, 2 * 10**e)
    pb = S.choose_parameters(d, bound="binomial")
    ps = S.choose_parameters(d, bound="smooth")
    info = {}
    K.OPS = 0
    h = S.class_number_subexp(d, info=info, params=ps, rng=random.Random(d))
    ops = K.OPS
    ref = K.class_number_bruteforce(d) if d < 10**8 else K.class_number(d)
    check(h == ref and info["certified"], f"d={d}: {h} != {ref} or not certified")

    def show(p):
        P = f"2^{p['P'].bit_length() - 1}" if p["width"] < p["LB"] else "cap"
        return f"{len(p['base']):>4} {p['LB']:>7} {P:>5}"
    print(f"   {d:>16} {h:>9} | {show(pb)} | {show(ps)} | {info['relations']:>4} "
          f"{info['trials'] / info['relations']:>6.1f} {ops:>9}")

print("Check 6: the knapsack bound against u log u, with Y = L(d)^(1/(2 sqrt 2))")
print("   columns: d, Y, split primes, u, log(X/LB)/(u log u) for the knapsack and the binomial bound")
for e in ((20, 40) if QUICK else (20, 30, 40, 60, 80, 100)):
    d = 10**e + 3
    while not (d % 4 == 3 and is_probable_prime(d)):
        d += 4
    D = -d
    Y = S.default_Y(d)
    split = [q for q in K.primes_upto(Y) if K.kronecker(D, q) == 1]
    lb = S.smooth_lower_bound(d, split, G=4)
    lbb = S.subgroup_lower_bound(d, split)[0]
    logX = math.log(d) / 2 - math.log(2)
    u = logX / math.log(Y)
    print(f"   10^{e}+{d - 10**e:<5} {Y:>7} {len(split):>6} {u:>6.2f} "
          f"{(logX - math.log(lb)) / (u * math.log(u)):>6.2f} {(logX - math.log(lbb)) / (u * math.log(u)):>6.2f}")

print(f"\nelapsed {time.time()-t0:.1f}s;  failures: {len(FAIL)}")
sys.exit(1 if FAIL else 0)
