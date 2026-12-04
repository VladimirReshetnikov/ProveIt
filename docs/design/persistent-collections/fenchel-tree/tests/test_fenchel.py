"""Tests for the Fenchel tree.

Three independent references are used:

  * ``fenchel.model.PQ``     explicit pieces; conjugates, infimal convolutions and
                             envelopes are *evaluated from their definitions*;
  * ``fenchel.naive``        the same class on a plain array, linear time;
  * closed-form answers and optimality conditions for the example solvers.

Everything is exact: integers and fractions only.
"""

import math
import random
from fractions import Fraction as F

import pytest

from fenchel import tree as T
from fenchel.apps import dispatch, fused_lasso, isotonic
from fenchel.model import PQ
from fenchel.naive import NaivePLQ
from fenchel.plq import INF, PLQ

SEEDS = range(12)


# ------------------------------------------------------------------ helpers
def check_plq(f):
    """Structural invariants of a function value."""
    vs = T.check(f.t)
    for (a0, a1), (b0, b1) in zip(vs, vs[1:]):
        assert a0 * b1 != a1 * b0, "collinear neighbours"
    col = lambda e, c: e[0] == 0 if c == INF else e[1] == c * e[0]
    if vs:
        assert not col(vs[0], f.lc), "first edge continues the left ray"
        assert not col(vs[-1], f.rc), "last edge continues the right ray"
    assert f.lc >= 0 and f.rc >= 0
    return vs


def rnd(rng, lo=-4, hi=4):
    """A small rational; integers are common so that ties are common."""
    return F(rng.randint(lo * 2, hi * 2), rng.choice([2, 2, 2, 1, 1, 3]))


def recipe(rng, k, ind=True):
    """A random sum of primitive terms."""
    out = [("quad", rng.choice([0, 0, 1, 2, F(1, 2)]), rng.randint(-2, 2), rng.randint(-2, 2))]
    for _ in range(k):
        kind = rng.choice(["abs", "hinge", "ramp2", "abs", "hinge", "quad"])
        if kind == "quad":
            out.append(("quad", rng.choice([0, 1, F(1, 3)]), rng.randint(-2, 2), 0))
        else:
            out.append((kind, rnd(rng), rng.choice([1, 1, 2, 3, F(1, 2)])))
    if ind and rng.random() < 0.5:
        lo = rnd(rng) if rng.random() < 0.7 else None
        hi = rnd(rng) if rng.random() < 0.7 else None
        if lo is not None and hi is not None and lo > hi:
            lo, hi = hi, lo
        if lo is not None or hi is not None:
            out.insert(rng.randint(1, len(out)), ("ind", lo, hi))
    return out


def build(cls, terms):
    """Build the sum term by term with the local operations of ``cls``."""
    if cls is PQ:
        f = PQ.quadratic(0)
        for t in terms:
            g = {"quad": lambda: PQ.quadratic(t[1], t[2], t[3]),
                 "abs": lambda: PQ.abs(t[1], t[2]),
                 "hinge": lambda: PQ.hinge(t[1], t[2]),
                 "ramp2": lambda: PQ.ramp2(t[1], t[2]),
                 "ind": lambda: PQ.indicator(t[1], t[2])}[t[0]]()
            f = f.add(g)
        return f
    f = cls.zero()
    for t in terms:
        if t[0] == "quad":
            f = f.add_quadratic(t[1], t[2], t[3])
        elif t[0] == "abs":
            f = f.add_abs(t[1], t[2])
        elif t[0] == "hinge":
            f = f.add_kink(t[1], t[2])
        elif t[0] == "ramp2":
            r = PLQ(t[1], 0, 0, 0, t[2], None) if cls is PLQ else NaivePLQ.ramp2(t[1], t[2])
            f = f.add(r)
        else:
            f = f.restrict(t[1], t[2])
    return f


def build_split(cls, terms, rng_seed):
    """Build two halves separately and merge them: exercises ``add``."""
    r = random.Random(rng_seed)
    left = [t[0] != "ind" and r.random() < 0.5 for t in terms]
    a = [t for t, side in zip(terms, left) if side]
    b = [t for t, side in zip(terms, left) if not side]
    return build(cls, a).add(build(cls, b))


def samples(*xss, extra=()):
    xs = sorted({F(x) for xs in xss for x in xs if x not in (INF, -INF)} | {F(0)} | set(extra))
    out = set(xs)
    for a, b in zip(xs, xs[1:]):
        out.add((a + b) / 2)
    out |= {xs[0] - 1, xs[0] - F(5, 2), xs[-1] + 1, xs[-1] + F(7, 3)}
    return sorted(out)


def same(f, g, xs):
    for x in xs:
        assert f.eval(x) == g.eval(x), ("eval", x)
        assert f.subdiff(x) == g.subdiff(x), ("subdiff", x)


def pair(rng, k=None, ind=True):
    terms = recipe(rng, rng.randint(0, 7) if k is None else k, ind)
    f = build(PLQ, terms) if rng.random() < 0.5 else build_split(PLQ, terms, rng.random())
    check_plq(f)
    return f, build(PQ, terms)


def xs_of(f, m):
    return samples([x for x, s in f.corners()], m.breaks())


def ss_of(f):
    return samples([s for x, s in f.corners()], extra=[F(1, 3), F(-7, 5)])


# --------------------------------------------------- 1. against definitions
@pytest.mark.parametrize("seed", SEEDS)
def test_pointwise_algebra(seed):
    rng = random.Random(seed)
    for _ in range(150):
        f, m = pair(rng)
        assert f.domain() == m.domain()
        same(f, m, xs_of(f, m))
        assert f.eval(f.x0) == f.v


@pytest.mark.parametrize("seed", SEEDS)
def test_conjugate_is_the_supremum(seed):
    rng = random.Random(100 + seed)
    for _ in range(150):
        f, m = pair(rng)
        c = f.conj()
        check_plq(c)
        for s in ss_of(f):
            assert c.eval(s) == m.conj_eval(s), s
        cc = c.conj()
        assert len(cc) == len(f)
        same(cc, m, xs_of(f, m))


@pytest.mark.parametrize("seed", SEEDS)
def test_infconv_is_the_infimum(seed):
    rng = random.Random(200 + seed)
    done = 0
    for _ in range(120):
        f, mf = pair(rng, rng.randint(0, 4))
        g, mg = pair(rng, rng.randint(0, 4))
        ys = samples([x for x, s in f.corners()], [x for x, s in g.corners()],
                     [a + b for a, _ in f.corners() for b, _ in g.corners()][:12])
        try:
            h = f.infconv(g)
        except ValueError:
            assert all(mf.infconv_eval(mg, y) == -INF for y in ys[:4])
            continue
        check_plq(h)
        done += 1
        for y in ys:
            assert h.eval(y) == mf.infconv_eval(mg, y), y
    assert done > 40


@pytest.mark.parametrize("seed", SEEDS)
def test_moreau_envelope_and_prox(seed):
    rng = random.Random(300 + seed)
    for _ in range(80):
        f, m = pair(rng)
        lam = rng.choice([1, 2, F(1, 2), F(3, 4)])
        e = f.moreau(lam)
        check_plq(e)
        kernel = PQ.quadratic(F(1) / lam)
        for y in xs_of(f, m)[::2]:
            assert e.eval(y) == m.infconv_eval(kernel, y)
            p = f.prox(y, lam)
            lo, hi = f.subdiff(p)
            assert lo <= (y - p) / lam <= hi           # optimality of the prox point
            assert e.eval(y) == f.eval(p) + (p - y) ** 2 / (2 * lam)
        # Moreau's identity: e_lam f (y) + e_{1/lam} f* (y / lam) = y^2 / (2 lam)
        d = f.conj().moreau(F(1) / lam)
        for y in ss_of(f)[::3]:
            assert e.eval(y) + d.eval(F(y) / lam) == F(y) ** 2 / (2 * lam)


@pytest.mark.parametrize("seed", SEEDS)
def test_plane_symmetries(seed):
    rng = random.Random(400 + seed)
    for _ in range(100):
        f, m = pair(rng)
        c, al, mu = rnd(rng), rng.choice([2, F(1, 3), 5]), rng.choice([2, F(1, 2), 3])
        a, b, k = rng.choice([0, 1, F(1, 2)]), rng.randint(-2, 2), rng.randint(-2, 2)
        cases = [
            (f.shift(c), m.shift(c)),
            (f.reflect(), m.reflect()),
            (f.scale(al), m.scale(al)),
            (f.dilate(mu), m.dilate(mu)),
            (f.dilate(-mu), m.reflect().dilate(mu)),
            (f.add_linear(b, k), m.add(PQ.quadratic(0, b, k))),
            (f.add_quadratic(a, b, k), m.add(PQ.quadratic(a, b, k))),
            (f.reflect().reflect(), m),
            (f.conj().add_linear(c).conj(), m.shift(c)),          # f*(s) + c s  <->  f(x - c)
        ]
        for g, mg in cases:
            check_plq(g)
            assert len(g) == len(f)
            assert g.domain() == mg.domain()
            same(g, mg, xs_of(g, mg))


@pytest.mark.parametrize("seed", SEEDS)
def test_local_edits(seed):
    rng = random.Random(500 + seed)
    for _ in range(100):
        f, m = pair(rng)
        a, w = rnd(rng), rng.choice([1, 2, F(1, 2)])
        g = f.add_kink(a, w)
        check_plq(g)
        same(g, m.add(PQ.hinge(a, w)), xs_of(g, m) + [a])
        back = g.add_kink(a, -w)                       # taking the kink out again
        check_plq(back)
        assert len(back) == len(f)
        same(back, m, xs_of(f, m))
        h = f.add_abs(a, w)
        check_plq(h)
        same(h, m.add(PQ.abs(a, w)), xs_of(h, m) + [a])
        same(h.add_abs(a, -w), m, xs_of(f, m))
        lo, hi = sorted([rnd(rng), rnd(rng)])
        for lo_, hi_ in ((lo, hi), (lo, None), (None, hi), (lo, lo)):
            mr = m.add(PQ.indicator(lo_, hi_))
            if mr is None:
                with pytest.raises(ValueError):
                    f.restrict(lo_, hi_)
                continue
            r = f.restrict(lo_, hi_)
            check_plq(r)
            assert r.domain() == mr.domain()
            same(r, mr, xs_of(r, mr))


@pytest.mark.parametrize("seed", SEEDS)
def test_dual_edits_are_infimal_convolutions(seed):
    rng = random.Random(600 + seed)
    for _ in range(60):
        f, m = pair(rng, rng.randint(0, 5))
        ys = xs_of(f, m)
        lo, hi = sorted([rng.randint(-3, 3), rng.randint(-3, 3)])
        support = PQ([(-INF, 0, 0, lo, 0), (0, INF, 0, hi, 0)])     # max(lo z, hi z)
        cases = [(lambda: f.clamp_slopes(lo, hi), support),
                 (lambda: f.prefix_min(), PQ.indicator(0, None)),
                 (lambda: f.suffix_min(), PQ.indicator(None, 0)),
                 (lambda: f.window_min(lo, hi), PQ.indicator(lo, hi))]
        for make, kernel in cases:
            try:
                g = make()
            except ValueError:
                assert m.infconv_eval(kernel, ys[0]) == -INF
                continue
            check_plq(g)
            for y in ys:
                assert g.eval(y) == m.infconv_eval(kernel, y), y


@pytest.mark.parametrize("seed", SEEDS)
def test_argmin_and_min(seed):
    rng = random.Random(700 + seed)
    for _ in range(150):
        f, m = pair(rng)
        assert f.min() == m.inf()
        am = f.argmin()
        if am is None:
            assert m.inf() == -INF
            continue
        lo, hi = am
        for z in (lo, hi):
            if z not in (INF, -INF):
                assert f.eval(z) == m.inf()
                sd = f.subdiff(z)
                assert sd[0] <= 0 <= sd[1]
        for z in xs_of(f, m):                          # nothing outside is a minimiser
            if not lo <= z <= hi:
                assert f.eval(z) > m.inf()


# ----------------------------------------------- 2. against the array version
def random_ops(rng, steps, pool_size=6, on_new=None):
    pool = []
    for _ in range(pool_size):
        terms = recipe(rng, rng.randint(0, 5))
        pool.append((build(PLQ, terms), build(NaivePLQ, terms)))
    for _ in range(steps):
        f, n = rng.choice(pool)
        g, m = rng.choice(pool)
        c, w = rnd(rng), rng.choice([1, 2, F(1, 2)])
        lo, hi = sorted([rnd(rng), rnd(rng)])
        if rng.random() < 0.3:
            lo = None
        elif rng.random() < 0.3:
            hi = None
        lam = rng.choice([1, 2, F(1, 2)])
        ops = {
            "conj": lambda z, o: z.conj(),
            "reflect": lambda z, o: z.reflect(),
            "shift": lambda z, o: z.shift(c),
            "add_linear": lambda z, o: z.add_linear(c, w),
            "add_quadratic": lambda z, o: z.add_quadratic(w, c),
            "moreau": lambda z, o: z.moreau(lam),
            "scale": lambda z, o: z.scale(lam),
            "dilate": lambda z, o: z.dilate(rng_mu),
            "restrict": lambda z, o: z.restrict(lo, hi),
            "add_kink": lambda z, o: z.add_kink(c, w),
            "del_kink": lambda z, o: z.add_kink(kx, kw),
            "add_abs": lambda z, o: z.add_abs(c, w),
            "clamp_slopes": lambda z, o: z.clamp_slopes(lo, hi),
            "prefix_min": lambda z, o: z.prefix_min(),
            "suffix_min": lambda z, o: z.suffix_min(),
            "window_min": lambda z, o: z.window_min(-w, c + 4),
            "add": lambda z, o: z.add(o),
            "infconv": lambda z, o: z.infconv(o),
        }
        name = rng.choice(sorted(ops))
        rng_mu = rng.choice([2, F(1, 2), -1, -3])
        kinks = [(x, f.subdiff(x)) for x, s in f.corners()]
        kinks = [(x, sd) for x, sd in kinks if sd[0] != sd[1] and INF not in sd and -INF not in sd]
        if name == "del_kink":
            if not kinks:
                continue
            kx, sd = rng.choice(kinks)
            kw = -(sd[1] - sd[0]) / rng.choice([1, 1, 2])
        try:
            r = ops[name](f, g)
        except ValueError:
            with pytest.raises(ValueError):
                ops[name](n, m)
            continue
        q = ops[name](n, m)
        check_plq(r)
        assert len(r) == len(q), name
        assert r.domain() == q.domain(), name
        same(r, q, samples(q.xs()))
        assert r.argmin() == q.argmin() and r.min() == q.min(), name
        if on_new:
            on_new(r)
        if len(r) <= 40:
            pool[rng.randrange(pool_size)] = (r, q)
    return pool


@pytest.mark.parametrize("seed", range(40))
def test_random_programs_agree_with_array_version(seed):
    random_ops(random.Random(1000 + seed), 60)


@pytest.mark.parametrize("seed", SEEDS)
def test_array_version_agrees_with_definitions(seed):
    rng = random.Random(1100 + seed)
    for _ in range(60):
        terms = recipe(rng, rng.randint(0, 5))
        n, m = build(NaivePLQ, terms), build(PQ, terms)
        same(n, m, samples(n.xs(), m.breaks()))
        c = n.conj()
        for s in samples([s for x, s in n.corners()]):
            assert c.eval(s) == m.conj_eval(s)


# ------------------------------------------------------------ 3. persistence
@pytest.mark.parametrize("seed", SEEDS)
def test_old_versions_never_change(seed):
    kept = []

    def remember(f):
        xs = samples([x for x, s in f.corners()])[:9]
        kept.append((f, f.corners(), (f.x0, f.s0, f.v, f.lc, f.rc),
                     [(f.eval(x), f.subdiff(x)) for x in xs], xs))

    random_ops(random.Random(2000 + seed), 80, on_new=remember)
    assert len(kept) > 30
    for f, corners, head, vals, xs in kept:
        assert f.corners() == corners
        assert (f.x0, f.s0, f.v, f.lc, f.rc) == head
        assert [(f.eval(x), f.subdiff(x)) for x in xs] == vals
        check_plq(f)


def test_branching_versions_share_structure():
    f = PLQ.zero()
    for i in range(1000):
        f = f.add_abs(i, 1)
    a0 = T.ALLOC[0]
    branches = [f.add_abs(F(2 * i + 1, 2), 1) for i in range(1000)]
    per_branch = (T.ALLOC[0] - a0) / 1000
    assert per_branch < 8 * math.log2(1000)
    assert all(len(b) == 2001 for b in branches) and len(f) == 1999
    assert f.eval(F(999, 2)) == 250000


# -------------------------------------------------------- 4. counted bounds
def many_kinks(n, quadratic=True):
    edges = []
    for i in range(n):
        edges.append((0, 1 + i % 3))
        edges.append((2, (i % 2) if quadratic else 0))
    return PLQ.from_edges(0, 0, 0, 0, 0, edges)


@pytest.mark.parametrize("n", [2 ** 6, 2 ** 10, 2 ** 14])
def test_operation_counts(n):
    f = many_kinks(n)
    N = len(f)
    lg = math.log2(N)
    assert f.t.h <= 1.4405 * math.log2(N + 2)
    rng = random.Random(n)

    def cost(fn):
        a, v = T.ALLOC[0], T.VISIT[0]
        fn()
        return T.ALLOC[0] - a, T.VISIT[0] - v

    for op in (f.conj, f.reflect, lambda: f.moreau(3), lambda: f.add_quadratic(2, 1),
               lambda: f.scale(5), lambda: f.dilate(F(1, 2)), lambda: f.shift(7),
               lambda: f.add_linear(1, 1)):
        assert cost(op)[0] <= 1                     # symmetries: one node, whatever n
    for _ in range(50):
        x = F(rng.randint(0, 4 * n), 2)
        assert cost(lambda: f.eval(x)) == (0, cost(lambda: f.eval(x))[1])
        assert cost(lambda: f.eval(x))[1] <= lg + 2
        assert cost(lambda: f.subdiff(x)) [0] == 0
        assert cost(lambda: f.conj().eval(x))[0] <= 1
        assert cost(lambda: f.add_kink(x, 1))[0] <= 9 * lg
        assert cost(lambda: f.add_abs(x, 1))[0] <= 9 * lg
        assert cost(lambda: f.restrict(x, x + 5))[0] <= 14 * lg
        assert cost(lambda: f.clamp_slopes(x, x + 5))[0] <= 14 * lg
        assert cost(lambda: f.argmin())[0] <= 1
    c = f.conj()
    assert cost(lambda: c.add_kink(5, 1))[0] <= 9 * lg      # edits under a pending map


@pytest.mark.parametrize("m", [1, 4, 16, 64, 256, 1024])
def test_merge_cost(m):
    n = 2 ** 14
    f = many_kinks(n)
    N = len(f)
    rng = random.Random(m)
    g = PLQ.zero()
    for _ in range(m // 2):
        g = g.add_abs(F(rng.randint(0, 8 * n), 4), 1)
    g = g.add(PLQ(F(rng.randint(0, 2 * n)), 0, 0, 0, 1, None))
    M = len(g) + 2                              # + the two ray edges that span() adds
    a = T.ALLOC[0]
    h = f.add(g)
    used = T.ALLOC[0] - a
    assert used <= 14 * M * (math.log2(N / M + 1) + 2)
    a = T.ALLOC[0]
    h2 = g.add(f)                                   # the order of the arguments must not matter
    assert T.ALLOC[0] - a <= 14 * M * (math.log2(N / M + 1) + 2)
    assert h2.corners() == h.corners()
    check_plq(h)
    assert len(h) <= N + 2 * M + 2
    # and it is the right function
    for x in [F(rng.randint(-10, 2 * n + 10)) for _ in range(20)]:
        assert h.eval(x) == f.eval(x) + g.eval(x)


# --------------------------------------------------------------- 5. errors
def test_rejected_operations():
    f = PLQ.quadratic(1).add_abs(0, 1)
    for bad in (lambda: f.add_quadratic(-1), lambda: f.moreau(0), lambda: f.scale(0),
                lambda: f.dilate(0), lambda: f.add_kink(3, -1), lambda: f.add_kink(0, -3),
                lambda: f.restrict(2, 1), lambda: f.window_min(2, 1),
                lambda: PLQ.indicator(0, 1).add(PLQ.indicator(2, 3)),
                lambda: PLQ.linear(1).infconv(PLQ.linear(2)),
                lambda: PLQ.linear(1).clamp_slopes(2, 3),
                lambda: f.deriv(0),
                lambda: PLQ.from_edges(0, 0, 0, 0, 0, [(1, -1)])):
        with pytest.raises(ValueError):
            bad()
    assert f.add_kink(0, -2).add_kink(0, 2).corners() == f.corners()
    assert PLQ.linear(1).min() == -INF and PLQ.linear(1).argmin() is None
    assert PLQ.point(3, 7).eval(3) == 7 and PLQ.point(3, 7).eval(4) == INF
    assert PLQ.point(3, 7).conj().eval(2) == -1          # 3 s - 7
    assert PLQ.zero().conj().domain() == (0, 0)
    assert PLQ.indicator(None, None).corners() == PLQ.zero().corners()


def test_textbook_conjugates():
    half = F(1, 2)
    q = PLQ.quadratic(1)
    assert all(q.conj().eval(s) == half * s * s for s in (-3, 0, F(5, 2)))    # self-dual
    a = PLQ.abs(0, 2)                                      # 2|x|  <->  indicator of [-2, 2]
    assert a.conj().domain() == (-2, 2) and a.conj().eval(1) == 0
    box = PLQ.indicator(-1, 3)                             # <-> support function max(-s, 3s)
    assert [box.conj().eval(s) for s in (-2, 0, 2)] == [2, 0, 6]
    huber = PLQ.abs(0, 1).moreau(1)                        # Huber's function
    assert [huber.eval(x) for x in (-3, -1, half, 2)] == [F(5, 2), half, F(1, 8), F(3, 2)]
    assert huber.conj().domain() == (-1, 1)                # x^2/2 on [-1, 1]
    assert huber.conj().eval(half) == F(1, 8)
    relu2 = PLQ(0, 0, 0, 0, 1, None)                       # max(0, x)^2 / 2
    assert relu2.conj().domain() == (0, INF) and relu2.conj().eval(4) == 8


def test_floats_are_accepted():
    """Floating point works, with ties decided by rounding (paper, section 9)."""
    f = PLQ.quadratic(0.5, -0.3).add_abs(0.25, 1.5).add_kink(1.75, 0.2).restrict(-3.0, 4.0)
    g = f.moreau(0.7).conj().conj()
    xs = [k / 7 for k in range(-30, 40)]
    for x in xs:
        direct = min(f.eval(z / 200) + (z / 200 - x) ** 2 / 1.4 for z in range(-600, 801))
        assert abs(g.eval(x) - direct) < 1e-3
        assert abs(f.conj().conj().eval(x) - f.eval(x)) < 1e-9 or f.eval(x) == INF
    h = f.infconv(PLQ.abs(0.0, 0.4))
    assert all(h.eval(x) <= f.eval(x) + 1e-12 for x in xs)


# --------------------------------------------------------- 6. applications
def pav(y, w):
    blocks = []
    for yi, wi in zip(y, w):
        blocks.append([F(yi) * wi, F(wi), 1])
        while len(blocks) > 1 and blocks[-2][0] / blocks[-2][1] > blocks[-1][0] / blocks[-1][1]:
            s, ww, c = blocks.pop()
            blocks[-1][0] += s
            blocks[-1][1] += ww
            blocks[-1][2] += c
    out = []
    for s, ww, c in blocks:
        out += [s / ww] * c
    return out


@pytest.mark.parametrize("seed", SEEDS)
def test_isotonic_l2_matches_pool_adjacent_violators(seed):
    rng = random.Random(3000 + seed)
    for _ in range(20):
        n = rng.randint(1, 40)
        y = [rng.randint(-9, 9) for _ in range(n)]
        w = [rng.randint(1, 4) for _ in range(n)]
        assert isotonic(y, w) == pav(y, w)


@pytest.mark.parametrize("seed", SEEDS)
def test_isotonic_l1_is_optimal(seed):
    rng = random.Random(3100 + seed)
    for _ in range(20):
        n = rng.randint(1, 25)
        y = [rng.randint(-6, 6) for _ in range(n)]
        w = [rng.randint(1, 3) for _ in range(n)]
        b = isotonic(y, w, loss="l1")
        assert all(p <= q for p, q in zip(b, b[1:]))
        got = sum(wi * abs(bi - yi) for wi, bi, yi in zip(w, b, y))
        vals = sorted(set(y))                       # some optimum uses data values only
        best = [0] * len(vals)
        for yi, wi in zip(y, w):
            run = INF
            for j, v in enumerate(vals):
                run = min(run, best[j])
                best[j] = run + wi * abs(v - yi)
        assert got == min(best)


@pytest.mark.parametrize("seed", SEEDS)
def test_fused_lasso_satisfies_optimality_conditions(seed):
    rng = random.Random(3200 + seed)
    for _ in range(20):
        n = rng.randint(1, 40)
        y = [rng.randint(-9, 9) for _ in range(n)]
        lam = rng.choice([F(1, 2), 1, 2, 5])
        b = fused_lasso(y, lam)
        u = 0                                       # lam * (subgradient of |b_{k+1} - b_k|)
        for k in range(n):
            u += b[k] - y[k]
            if k == n - 1:
                assert u == 0
            elif b[k + 1] > b[k]:
                assert u == lam
            elif b[k + 1] < b[k]:
                assert u == -lam
            else:
                assert -lam <= u <= lam


@pytest.mark.parametrize("seed", SEEDS)
def test_dispatch_is_optimal(seed):
    rng = random.Random(3300 + seed)
    for _ in range(20):
        k = rng.randint(1, 9)
        costs, caps = [], []
        for _ in range(k):
            cap = rng.randint(1, 6)
            c = PLQ.quadratic(rng.choice([0, 1, 2, F(1, 2)]), rng.randint(0, 4))
            if rng.random() < 0.5:
                c = c.add_kink(rng.randint(0, cap), rng.randint(1, 3))
            costs.append(c.restrict(0, cap))
            caps.append(cap)
        demand = F(rng.randint(0, 2 * sum(caps)), 2)
        total, price, alloc = dispatch(costs, demand)
        assert sum(alloc) == demand
        assert all(0 <= a <= cap for a, cap in zip(alloc, caps))
        assert sum(c.eval(a) for c, a in zip(costs, alloc)) == total
        for c, a in zip(costs, alloc):              # equal marginal cost
            lo, hi = c.subdiff(a)
            assert lo <= price <= hi
