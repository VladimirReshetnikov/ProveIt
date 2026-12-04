"""The same function class on a plain list of corners, every operation in
linear time.  This is the array representation that the tree is measured
against (it follows the graph-matrix model of Gardiner and Lucet) and the
second, independently written implementation that the tests compare with.
"""

from .tree import div

INF = float("inf")


def _half(z):
    return div(z, 2)


class _Hinge:
    """The term w max(0, x - a), with w of either sign, as a slope oracle."""

    def __init__(self, a, w):
        self.a, self.w, self.lc, self.rc = a, w, 0, 0

    def xs(self):
        return [self.a]

    def domain(self):
        return -INF, INF

    def subdiff(self, x):
        if x < self.a:
            return 0, 0
        if x > self.a:
            return self.w, self.w
        return 0, self.w

    def eval(self, x):
        return self.w * (x - self.a) if x > self.a else 0


class NaivePLQ:
    def __init__(self, pts, v, lc, rc):
        self.pts = pts          # corners (x, s) of the subdifferential graph
        self.v = v              # value at the first corner
        self.lc = lc
        self.rc = rc

    # ------------------------------------------------------------ building
    @staticmethod
    def zero():
        return NaivePLQ([(0, 0)], 0, 0, 0)

    @staticmethod
    def quadratic(a, b=0, c=0):
        return NaivePLQ.zero().add_quadratic(a, b, c)

    @staticmethod
    def indicator(lo=None, hi=None):
        return NaivePLQ.zero().restrict(lo, hi)

    @staticmethod
    def hinge(a=0, w=1):
        return NaivePLQ.zero().add_kink(a, w)

    @staticmethod
    def abs(a=0, w=1):
        return NaivePLQ.zero().add_abs(a, w)

    @staticmethod
    def ramp2(a, w):
        return NaivePLQ([(a, 0)], 0, 0, w)

    # ------------------------------------------------------------- reading
    def __len__(self):
        return len(self.pts) - 1

    def xs(self):
        return [p[0] for p in self.pts]

    def corners(self):
        return list(self.pts)

    def domain(self):
        return (self.pts[0][0] if self.lc == INF else -INF,
                self.pts[-1][0] if self.rc == INF else INF)

    def eval(self, x):
        x0, s0 = self.pts[0]
        if x < x0:
            if self.lc == INF:
                return INF
            d = x - x0
            return self.v + s0 * d + _half(self.lc * d * d)
        val = self.v
        for (px, ps), (qx, qs) in zip(self.pts, self.pts[1:]):
            if x >= qx:
                val += _half((ps + qs) * (qx - px))
            elif x > px:
                d = x - px
                return val + ps * d + _half(div((qs - ps) * d * d, qx - px))
            else:
                return val
        xe, se = self.pts[-1]
        if x == xe:
            return val
        if self.rc == INF:
            return INF
        d = x - xe
        return val + se * d + _half(self.rc * d * d)

    __call__ = eval

    def subdiff(self, x):
        x0, s0 = self.pts[0]
        xe, se = self.pts[-1]
        if x < x0:
            if self.lc == INF:
                return None
            s = s0 + self.lc * (x - x0)
            return s, s
        if x > xe:
            if self.rc == INF:
                return None
            s = se + self.rc * (x - xe)
            return s, s
        cand = [ps for px, ps in self.pts if px == x]
        for (px, ps), (qx, qs) in zip(self.pts, self.pts[1:]):
            if px < x < qx:
                cand.append(ps + div((qs - ps) * (x - px), qx - px))
        lo, hi = min(cand), max(cand)
        if x == x0 and self.lc == INF:
            lo = -INF
        if x == xe and self.rc == INF:
            hi = INF
        return lo, hi

    def argmin(self):
        return self.conj().subdiff(0)

    def min(self):
        m = self.conj().eval(0)
        return -INF if m == INF else -m

    # ------------------------------------------------- maps of the plane: O(n)
    def conj(self):
        x0, s0 = self.pts[0]
        sw = lambda c: INF if c == 0 else (0 if c == INF else div(1, c))
        return NaivePLQ([(s, x) for x, s in self.pts], x0 * s0 - self.v,
                        sw(self.lc), sw(self.rc))

    def reflect(self):
        return NaivePLQ([(-x, -s) for x, s in reversed(self.pts)],
                        self.eval(self.pts[-1][0]), self.rc, self.lc)

    def shift(self, c):
        return NaivePLQ([(x + c, s) for x, s in self.pts], self.v, self.lc, self.rc)

    def add_linear(self, b, c=0):
        return NaivePLQ([(x, s + b) for x, s in self.pts],
                        self.v + b * self.pts[0][0] + c, self.lc, self.rc)

    def add_quadratic(self, a, b=0, c=0):
        x0 = self.pts[0][0]
        return NaivePLQ([(x, s + a * x + b) for x, s in self.pts],
                        self.v + _half(a * x0 * x0) + b * x0 + c,
                        self.lc + a, self.rc + a)

    def moreau(self, lam):
        s0 = self.pts[0][1]
        ray = lambda c: div(1, lam) if c == INF else div(c, 1 + lam * c)
        return NaivePLQ([(x + lam * s, s) for x, s in self.pts],
                        self.v + _half(lam * s0 * s0), ray(self.lc), ray(self.rc))

    def scale(self, al):
        return NaivePLQ([(x, al * s) for x, s in self.pts], al * self.v,
                        self.lc * al, self.rc * al)

    def dilate(self, mu):
        if mu < 0:
            return self.reflect().dilate(-mu)
        ray = lambda c: c if c == INF else div(c, mu * mu)
        return NaivePLQ([(mu * x, div(s, mu)) for x, s in self.pts], self.v,
                        ray(self.lc), ray(self.rc))

    # ------------------------------------------------------- everything else
    def add(self, g):
        f = self
        lo = max(f.domain()[0], g.domain()[0])
        hi = min(f.domain()[1], g.domain()[1])
        if lo > hi:
            raise ValueError("the sum is +infinity everywhere")
        X = {x for x in f.xs() + g.xs() if lo <= x <= hi}
        X |= {z for z in (lo, hi) if z not in (INF, -INF)}
        X = sorted(X)
        pts = []
        for x in X:
            lf, hf = f.subdiff(x)
            lg, hg = g.subdiff(x)
            l, h = lf + lg, hf + hg
            if h < l:
                raise ValueError("the result would not be convex")
            if l != -INF:
                pts.append((x, l))
            if h != INF and (h != l or l == -INF):
                pts.append((x, h))
            if l == -INF and h == INF:
                pts.append((x, 0))
        lc = INF if lo != -INF else f.lc + g.lc
        rc = INF if hi != INF else f.rc + g.rc
        return _canon(pts, f.eval(X[0]) + g.eval(X[0]), lc, rc)

    __add__ = add

    def restrict(self, lo=None, hi=None):
        ind = NaivePLQ([(0, 0)], 0, 0, 0)
        if lo is not None:
            ind = NaivePLQ([(lo, 0)], 0, INF, 0)
            if hi is not None:
                ind = NaivePLQ([(lo, 0), (hi, 0)] if hi > lo else [(lo, 0)], 0, INF, INF)
                if hi < lo:
                    raise ValueError("empty domain")
        elif hi is not None:
            ind = NaivePLQ([(hi, 0)], 0, 0, INF)
        try:
            return self.add(ind)
        except ValueError:
            raise ValueError("empty domain") from None

    def add_kink(self, a, w):
        return self if w == 0 else self.add(_Hinge(a, w))

    def add_abs(self, a, w):
        return self.add_linear(-w, w * a).add_kink(a, 2 * w)

    def clamp_slopes(self, lo=None, hi=None):
        try:
            return self.conj().restrict(lo, hi).conj()
        except ValueError:
            raise ValueError("unbounded below") from None

    def prefix_min(self):
        return self.clamp_slopes(None, 0)

    def suffix_min(self):
        return self.clamp_slopes(0, None)

    def window_min(self, a, b):
        if a > b:
            raise ValueError("empty window")
        return self.conj().add_linear(a).add_kink(0, b - a).conj()

    def infconv(self, g):
        try:
            return self.conj().add(g.conj()).conj()
        except ValueError:
            raise ValueError("unbounded below") from None


def _canon(pts, v, lc, rc):
    out = []
    for p in pts:
        if out and out[-1] == p:
            continue
        if len(out) >= 2:
            a, b = out[-2], out[-1]
            if (b[0] - a[0]) * (p[1] - b[1]) == (b[1] - a[1]) * (p[0] - b[0]):
                out[-1] = p
                continue
        out.append(p)

    def col(p, q, c):
        dx, ds = q[0] - p[0], q[1] - p[1]
        return dx == 0 if c == INF else ds == c * dx

    while len(out) >= 2 and col(out[0], out[1], lc):
        (px, ps), (qx, qs) = out[0], out[1]
        v = v + _half((ps + qs) * (qx - px))
        out.pop(0)
    while len(out) >= 2 and col(out[-2], out[-1], rc):
        out.pop()
    return NaivePLQ(out, v, lc, rc)
