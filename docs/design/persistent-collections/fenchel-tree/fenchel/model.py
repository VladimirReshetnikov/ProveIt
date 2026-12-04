"""Reference model: a convex piecewise-quadratic function as an explicit list
of pieces, with every operation computed from its definition.

This file knows nothing about subdifferential graphs.  A function is a list of
pieces (lo, hi, a, b, c) meaning f(x) = a x^2 + b x + c on [lo, hi]; conjugates
and infimal convolutions are not represented but *evaluated*, as the supremum
or infimum that defines them, piece by piece.  It exists only to test against.
"""

from fractions import Fraction

INF = float("inf")


class PQ:
    def __init__(self, pieces):
        self.p = list(pieces)

    # ------------------------------------------------------------ primitives
    @staticmethod
    def quadratic(a, b=0, c=0):
        """a x^2 / 2 + b x + c"""
        return PQ([(-INF, INF, Fraction(a, 2), b, c)])

    @staticmethod
    def indicator(lo=None, hi=None):
        return PQ([(-INF if lo is None else lo, INF if hi is None else hi, 0, 0, 0)])

    @staticmethod
    def hinge(a, w):
        return PQ([(-INF, a, 0, 0, 0), (a, INF, 0, w, -w * a)])

    @staticmethod
    def abs(a, w):
        return PQ([(-INF, a, 0, -w, w * a), (a, INF, 0, w, -w * a)])

    @staticmethod
    def ramp2(a, w):
        """w max(0, x - a)^2 / 2"""
        h = Fraction(w, 2)
        return PQ([(-INF, a, 0, 0, 0), (a, INF, h, -w * a, h * a * a)])

    # --------------------------------------------------------------- reading
    def domain(self):
        return self.p[0][0], self.p[-1][1]

    def eval(self, x):
        for lo, hi, a, b, c in self.p:
            if lo <= x <= hi:
                return a * x * x + b * x + c
        return INF

    def subdiff(self, x):
        dlo, dhi = self.domain()
        if x < dlo or x > dhi:
            return None
        lo = -INF if x == dlo else None
        hi = INF if x == dhi else None
        for l, h, a, b, c in self.p:
            if l < x <= h and lo is None:
                lo = 2 * a * x + b
            if l <= x < h and hi is None:
                hi = 2 * a * x + b
        return lo, hi

    def breaks(self):
        out = []
        for lo, hi, a, b, c in self.p:
            for z in (lo, hi):
                if z not in (INF, -INF) and z not in out:
                    out.append(z)
        return out

    # ------------------------------------------------------ pointwise algebra
    def add(self, g):
        lo = max(self.domain()[0], g.domain()[0])
        hi = min(self.domain()[1], g.domain()[1])
        if lo > hi:
            return None
        cuts = sorted({z for z in self.breaks() + g.breaks() if lo < z < hi})
        ends = [lo] + cuts + [hi]
        out = []
        for l, h in zip(ends, ends[1:]) if lo < hi else [(lo, hi)]:
            if l == -INF and h == INF:
                m = 0
            elif l == -INF:
                m = h - 1
            elif h == INF:
                m = l + 1
            else:
                m = (Fraction(l) + h) / 2
            pf = next(q for q in self.p if q[0] <= m <= q[1])
            pg = next(q for q in g.p if q[0] <= m <= q[1])
            out.append((l, h, pf[2] + pg[2], pf[3] + pg[3], pf[4] + pg[4]))
        return PQ(out)

    def shift(self, d):
        """x -> f(x - d)"""
        return PQ([(lo + d, hi + d, a, b - 2 * a * d, a * d * d - b * d + c)
                   for lo, hi, a, b, c in self.p])

    def reflect(self):
        return PQ([(-hi, -lo, a, -b, c) for lo, hi, a, b, c in reversed(self.p)])

    def dilate(self, mu):
        """y -> f(y / mu), mu > 0"""
        mu = Fraction(mu)
        return PQ([(lo * mu if lo != -INF else lo, hi * mu if hi != INF else hi,
                    a / (mu * mu), b / mu, c) for lo, hi, a, b, c in self.p])

    def scale(self, al):
        return PQ([(lo, hi, a * al, b * al, c * al) for lo, hi, a, b, c in self.p])

    # --------------------------------------------- suprema and infima, by definition
    def conj_eval(self, s):
        """sup over x of s x - f(x)"""
        best = -INF
        for lo, hi, a, b, c in self.p:
            k = s - b
            if a > 0:
                x = max(lo, min(hi, Fraction(k) / (2 * a)))
            elif k > 0:
                if hi == INF:
                    return INF
                x = hi
            elif k < 0:
                if lo == -INF:
                    return INF
                x = lo
            else:
                x = lo if lo != -INF else (hi if hi != INF else 0)
            val = s * x - (a * x * x + b * x + c)
            if val > best:
                best = val
        return best

    def inf(self):
        m = self.conj_eval(0)
        return -INF if m == INF else -m

    def infconv_eval(self, g, y):
        """inf over x of f(x) + g(y - x)"""
        h = self.add(g.reflect().shift(y))
        return INF if h is None else h.inf()
