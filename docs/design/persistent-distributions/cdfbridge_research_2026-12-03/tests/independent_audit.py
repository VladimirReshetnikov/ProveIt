"""Independent exact audit of CDFBridge, including direct stop-loss hinges."""
from pathlib import Path
import sys
import random
import itertools
import json
import hashlib
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from cdfbridge import Arena, compare, validate


def oracle(xs, a, b):
    A, B = sum(a), sum(b)
    p, q = [x/A for x in a], [x/B for x in b]
    prefix = w1 = l2 = signed = F(0)
    Ds, Hs = [F(0)], [F(0)]
    for i, x in enumerate(xs):
        prefix += p[i]-q[i]
        Ds.append(prefix)
        if i+1 < len(xs):
            gap = xs[i+1]-x
            w1 += gap*abs(prefix)
            l2 += gap*prefix*prefix
            signed += gap*prefix
            Hs.append(signed)
    mean = sum(x*(u-v) for x, u, v in zip(xs, p, q))
    calls = [sum((u-v)*max(x-t, 0) for x, u, v in zip(xs, p, q)) for t in xs]
    calls.extend([mean, F(0)])
    return dict(
        wasserstein1=w1, cdf_squared_l2=l2, signed_cdf_area=signed,
        kolmogorov_smirnov=max(map(abs, Ds)), minimum_cdf_difference=min(Ds),
        maximum_cdf_difference=max(Ds), minimum_integrated_cdf_difference=min(Hs),
        maximum_integrated_cdf_difference=max(Hs), mean_p_minus_q=mean,
        minimum_stop_loss_difference=min(calls), maximum_stop_loss_difference=max(calls),
        p_stochastically_le_q=min(Ds)>=0, q_stochastically_le_p=max(Ds)<=0,
        p_increasing_convex_le_q=max(calls)<=0,
        q_increasing_convex_le_p=min(calls)>=0,
        p_convex_le_q=mean==0 and max(calls)<=0,
        q_convex_le_p=mean==0 and min(calls)>=0)


def check(xs, pa, pb, a, b):
    r = compare(pa, pb)
    for k, v in oracle(xs, a, b).items():
        if getattr(r, k) != v:
            raise AssertionError((k, xs, a, b, getattr(r, k), v))
    assert r.final_cdf_difference == 0
    return 1


def main():
    cases = 0
    for n in range(1, 4):
        xs = tuple(F(i*i+3*i) for i in range(n))
        arena = Arena(xs)
        entries = [(a, arena.build(a))
                   for a in itertools.product(map(F, range(3)), repeat=n) if sum(a)>0]
        for a, pa in entries:
            for b, pb in entries:
                cases += check(xs, pa, pb, a, b)

    rng = random.Random(985591)
    zero_rejects = 0
    for n in [1, 2, 3, 5, 8, 16, 31]:
        xs, pos = [], F(-11)
        for _ in range(n):
            pos += F(rng.randint(1, 13), rng.randint(1, 5))
            xs.append(pos)
        arena = Arena(xs)
        a = tuple(F(rng.randrange(4)) for _ in xs)
        versions = [(arena.build(a), a)]
        for _ in range(200):
            old, a = rng.choice(versions)
            op = rng.randrange(3)
            if op == 0:
                i = rng.randrange(n)
                w = F(rng.randrange(8), rng.randint(1, 7))
                new = old.assign(i, w)
                b = list(a)
                b[i] = w
                b = tuple(b)
            elif op == 1:
                lo = rng.randrange(n+1)
                hi = rng.randrange(lo, n+1)
                scale = F(rng.randrange(5), rng.randint(1, 4))
                new = old.scale(lo, hi, scale)
                b = tuple(w*scale if lo<=i<hi else w for i, w in enumerate(a))
            else:
                scale = F(rng.randrange(5), rng.randint(1, 4))
                new = old.global_scale(scale)
                b = tuple(w*scale for w in a)
            assert old.weights() == a
            assert new.weights() == b
            validate(new)
            versions.append((new, b))
            for _ in range(4):
                pv, aa = rng.choice(versions)
                qv, bb = rng.choice(versions)
                if sum(aa) == 0 or sum(bb) == 0:
                    try:
                        compare(pv, qv)
                    except ValueError:
                        zero_rejects += 1
                    else:
                        raise AssertionError('zero mass not rejected')
                else:
                    cases += check(xs, pv, qv, aa, bb)

    xs = list(map(F, [0, 1, 100, 101]))
    arena = Arena(xs)
    p = arena.build([2, 0, 0, 1])
    q = p.assign(0, 1).assign(3, 2)
    r = compare(p, q)
    assert r.wasserstein1 == F(101, 3)
    assert r.work.both_zero_blocks > 0
    cases += check(xs, p, q, list(map(F, [2, 0, 0, 1])), list(map(F, [1, 0, 0, 2])))
    source = Path(__file__).resolve().parents[1] / 'src' / 'cdfbridge.py'
    print(json.dumps({
        'status': 'passed',
        'seed': 985591,
        'independent_exact_comparisons': cases,
        'exhaustive_small_comparisons': 744,
        'zero_total_rejections': zero_rejects,
        'branching_edits': 1400,
        'branching_support_sizes': [1, 2, 3, 5, 8, 16, 31],
        'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
        'oracle': 'direct CDF sums and direct stop-loss hinge sums; no eager_compare call',
        'arithmetic': 'fractions.Fraction'
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
