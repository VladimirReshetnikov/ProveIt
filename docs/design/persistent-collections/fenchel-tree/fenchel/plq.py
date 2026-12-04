"""Convex piecewise linear-quadratic functions of one real variable.

A function f in the class is stored as the graph of its subdifferential, a
monotone polyline in the (x, s) plane running from south-west to north-east:

    left ray  |  corner (x0, s0)  |  edge vectors (dx, ds) ...  |  right ray

* a horizontal edge (dx, 0) is a linear piece of f with slope s,
* a vertical edge (0, ds) is a kink where the slope jumps by ds,
* a slanted edge (dx, ds) is a quadratic piece with curvature ds/dx,
* a ray is described by its curvature c in [0, +inf]: 0 means that f
  continues linearly, +inf (a vertical ray) that the domain ends there.

The edge vectors live in a ``fenchel.tree``; the first corner (x0, s0) and the
value v = f(x0) are kept outside it.  Every operation returns a new function
and shares structure with its arguments; nothing is ever modified.

Exact arithmetic: use ``int`` and ``fractions.Fraction`` values.  Floats are
accepted, but then ties are decided by rounding (see the paper, section 8).
"""

from fractions import Fraction

from . import tree as T
from .tree import div

INF = float("inf")

_SWAP = (0, 1, 1, 0)
_NEG = (-1, 0, 0, -1)


def _half(z):
    return div(z, 2)


def _col(a0, a1, c):
    """Is the edge (a0, a1) collinear with a ray of curvature c?"""
    if c == INF:
        return a0 == 0
    return a1 == c * a0


def _ray(m, c):
    """Curvature of a ray after the linear map m (sign of m ignored)."""
    r0, r1 = (0, 1) if c == INF else (1, c)
    q0 = abs(m[0] * r0 + m[1] * r1)
    q1 = abs(m[2] * r0 + m[3] * r1)
    return INF if q0 == 0 else div(q1, q0)


class PLQ:
    """A closed proper convex piecewise linear-quadratic function on the line."""

    __slots__ = ("x0", "s0", "v", "lc", "rc", "t")

    def __init__(self, x0, s0, v, lc, rc, t):
        self.x0 = x0            # first corner of the polyline
        self.s0 = s0
        self.v = v              # f(x0)
        self.lc = lc            # curvature of the left ray  (INF: domain ends)
        self.rc = rc            # curvature of the right ray
        self.t = t              # tree of edge vectors, or None

    # ------------------------------------------------------------ building
    @staticmethod
    def zero():
        return PLQ(0, 0, 0, 0, 0, None)

    @staticmethod
    def const(c):
        return PLQ(0, 0, c, 0, 0, None)

    @staticmethod
    def linear(b, c=0):
        """x -> b x + c"""
        return PLQ(0, b, c, 0, 0, None)

    @staticmethod
    def quadratic(a, b=0, c=0):
        """x -> a x^2 / 2 + b x + c, with a >= 0"""
        return PLQ.zero().add_quadratic(a, b, c)

    @staticmethod
    def indicator(lo=None, hi=None):
        """0 on [lo, hi], +inf outside; None is an infinite end."""
        return PLQ.zero().restrict(lo, hi)

    @staticmethod
    def point(a, c=0):
        """c at x = a, +inf elsewhere"""
        return PLQ(a, 0, c, INF, INF, None)

    @staticmethod
    def hinge(a=0, w=1):
        """x -> w max(0, x - a)"""
        return PLQ.zero().add_kink(a, w)

    @staticmethod
    def abs(a=0, w=1):
        """x -> w |x - a|"""
        return PLQ.zero().add_abs(a, w)

    @staticmethod
    def from_edges(x0, s0, v, lc, rc, edges):
        """Bulk load in O(n): first corner, value there, ray curvatures and
        the edge vectors in order."""
        for a0, a1 in edges:
            if a0 < 0 or a1 < 0 or (a0 == 0 and a1 == 0):
                raise ValueError("edge vectors must be non-zero and non-negative")
        out = []
        for e in edges:                         # merge collinear neighbours
            if out and out[-1][0] * e[1] == out[-1][1] * e[0]:
                out[-1] = (out[-1][0] + e[0], out[-1][1] + e[1])
            else:
                out.append(e)
        return _norm(x0, s0, v, lc, rc, T.from_vectors(out))

    # ------------------------------------------------------------- reading
    def __len__(self):
        """Number of edges of the polyline (pieces and kinks between the rays)."""
        return T.count(self.t)

    def _end(self):
        """Last corner of the polyline and the value there."""
        d0, d1, w = T.total(self.t)
        return (self.x0 + d0, self.s0 + d1,
                self.v + self.s0 * d0 + _half(d0 * d1 - w))

    def domain(self):
        """(lo, hi), the closed interval where f is finite."""
        lo = self.x0 if self.lc == INF else -INF
        hi = self._end()[0] if self.rc == INF else INF
        return lo, hi

    def slopes(self):
        """(lo, hi), the closure of the set of slopes of f."""
        return self.conj().domain()

    def eval(self, x):
        """f(x); +inf outside the domain.  O(log n), no allocation."""
        t = x - self.x0
        if t < 0:
            if self.lc == INF:
                return INF
            return self.v + self.s0 * t + _half(self.lc * t * t)
        p0, p1, w, edge = T.walk(self.t, t, False)
        val = self.v + self.s0 * p0 + _half(p0 * p1 - w)
        d = t - p0
        if d == 0:
            return val
        s = self.s0 + p1
        if edge is not None:
            return val + s * d + _half(div(edge[1] * d * d, edge[0]))
        if self.rc == INF:
            return INF
        return val + s * d + _half(self.rc * d * d)

    __call__ = eval

    def subdiff(self, x):
        """The subdifferential at x as an interval (lo, hi), possibly with
        infinite ends; None outside the domain.  O(log n), no allocation."""
        t = x - self.x0
        if t < 0:
            if self.lc == INF:
                return None
            s = self.s0 + self.lc * t
            return s, s
        p0, p1, w, edge = T.walk(self.t, t, False)
        if p0 < t:
            d = t - p0
            if edge is not None:
                s = self.s0 + p1 + div(edge[1] * d, edge[0])
            elif self.rc == INF:
                return None
            else:
                s = self.s0 + p1 + self.rc * d
            return s, s
        lo = -INF if (t == 0 and self.lc == INF) else self.s0 + p1
        q0, q1, w, edge = T.walk(self.t, t, True)
        hi = self.s0 + q1
        if self.rc == INF:
            d0, d1, _ = T.total(self.t)
            if q0 == d0 and q1 == d1:
                hi = INF
        return lo, hi

    def deriv(self, x):
        """f'(x) where f is differentiable; raises otherwise."""
        sd = self.subdiff(x)
        if sd is None or sd[0] != sd[1]:
            raise ValueError("not differentiable there")
        return sd[0]

    def argmin(self):
        """The interval (lo, hi) of minimisers, or None if f is unbounded below."""
        return self.conj().subdiff(0)

    def min(self):
        """inf f (-inf if unbounded below)."""
        m = self.conj().eval(0)
        return -INF if m == INF else -m

    def prox(self, y, lam=1):
        """argmin_x f(x) + (x - y)^2 / (2 lam)."""
        return y - lam * self.moreau(lam).deriv(y)

    def edges(self):
        """The edge vectors, in order.  O(n)."""
        return T.vectors(self.t)

    def corners(self):
        """The corners (x, s) of the subdifferential graph.  O(n)."""
        x, s = self.x0, self.s0
        out = [(x, s)]
        for a0, a1 in T.vectors(self.t):
            x += a0
            s += a1
            out.append((x, s))
        return out

    # ----------------------------------------- symmetries of the plane: O(1)
    def conj(self):
        """The Legendre-Fenchel conjugate f*(s) = sup_x (s x - f(x))."""
        return PLQ(self.s0, self.x0, self.x0 * self.s0 - self.v,
                   _ray(_SWAP, self.lc), _ray(_SWAP, self.rc),
                   T.apply(self.t, _SWAP))

    def reflect(self):
        """x -> f(-x)"""
        xe, se, ve = self._end()
        return PLQ(-xe, -se, ve, self.rc, self.lc, T.apply(self.t, _NEG))

    def shift(self, c):
        """x -> f(x - c)"""
        return PLQ(self.x0 + c, self.s0, self.v, self.lc, self.rc, self.t)

    def add_linear(self, b, c=0):
        """f + (b x + c)"""
        return PLQ(self.x0, self.s0 + b, self.v + b * self.x0 + c,
                   self.lc, self.rc, self.t)

    def add_const(self, c):
        return PLQ(self.x0, self.s0, self.v + c, self.lc, self.rc, self.t)

    def add_quadratic(self, a, b=0, c=0):
        """f + (a x^2 / 2 + b x + c), with a >= 0"""
        if a < 0:
            raise ValueError("a must be non-negative")
        x0 = self.x0
        t, lc, rc = self.t, self.lc, self.rc
        if a != 0:
            m = (1, 0, a, 1)
            t, lc, rc = T.apply(t, m), _ray(m, lc), _ray(m, rc)
        return PLQ(x0, self.s0 + a * x0 + b,
                   self.v + _half(a * x0 * x0) + b * x0 + c, lc, rc, t)

    def moreau(self, lam):
        """The Moreau envelope y -> min_x f(x) + (x - y)^2 / (2 lam), lam > 0."""
        if lam <= 0:
            raise ValueError("lam must be positive")
        m = (1, lam, 0, 1)
        s0 = self.s0
        return PLQ(self.x0 + lam * s0, s0, self.v + _half(lam * s0 * s0),
                   _ray(m, self.lc), _ray(m, self.rc), T.apply(self.t, m))

    def scale(self, alpha):
        """alpha f, with alpha > 0"""
        if alpha <= 0:
            raise ValueError("alpha must be positive")
        m = (1, 0, 0, alpha)
        return PLQ(self.x0, alpha * self.s0, alpha * self.v,
                   _ray(m, self.lc), _ray(m, self.rc), T.apply(self.t, m))

    def dilate(self, mu):
        """y -> f(y / mu), with mu != 0"""
        if mu == 0:
            raise ValueError("mu must be non-zero")
        if mu < 0:
            return self.reflect().dilate(-mu)
        m = (mu, 0, 0, div(1, mu))
        return PLQ(mu * self.x0, div(self.s0, mu), self.v,
                   _ray(m, self.lc), _ray(m, self.rc), T.apply(self.t, m))

    # ------------------------------------------------- local edits: O(log n)
    def _cut_right(self, hi):
        lo_d, hi_d = self.domain()
        if hi < lo_d:
            raise ValueError("empty domain")
        if hi >= hi_d:
            return self
        t = hi - self.x0
        if t < 0:                               # on the left ray
            return PLQ(hi, self.s0 + self.lc * t, self.eval(hi),
                       self.lc, INF, None)
        d0 = T.total(self.t)[0]
        if t > d0:                              # on the right ray
            d = t - d0
            tr = T.cat(self.t, T.single(d, self.rc * d))
        else:
            tr = T.split(self.t, t, True)[0]
        return _norm(self.x0, self.s0, self.v, self.lc, INF, tr)

    def restrict(self, lo=None, hi=None):
        """f + indicator of [lo, hi]; None is an infinite end."""
        g = self
        if hi is not None:
            g = g._cut_right(hi)
        if lo is not None:
            g = g.reflect()._cut_right(-lo).reflect()
        return g

    def add_kink(self, a, w):
        """f + w max(0, x - a).  A negative w takes a kink back out and is
        accepted only if the result is still convex."""
        if w == 0:
            return self
        lo_d, hi_d = self.domain()
        if a >= hi_d:
            return self                         # no effect on the domain
        if a <= lo_d:
            return self.add_linear(w, -w * a)
        t = a - self.x0
        d0 = T.total(self.t)[0]
        if w < 0:
            if t < 0 or t > d0:
                raise ValueError("no kink there: the result would not be convex")
            L, R = T.split(self.t, t, True)
            if L is None:
                raise ValueError("no kink there: the result would not be convex")
            L, (b0, b1) = T.pop_last(L)
            if b0 != 0 or b1 < -w:
                raise ValueError("kink too small: the result would not be convex")
            if b1 > -w:
                L = T.join(L, 0, b1 + w, None)
            return _norm(self.x0, self.s0, self.v, self.lc, self.rc, T.cat(L, R))
        kink = T.single(0, w)
        if t < 0:                               # on the left ray
            d = -t
            tr = T.cat(T.cat(kink, T.single(d, self.lc * d)), self.t)
            return _norm(a, self.s0 - self.lc * d, self.eval(a),
                         self.lc, self.rc, tr)
        if t > d0:                              # on the right ray
            d = t - d0
            tr = T.cat(T.cat(self.t, T.single(d, self.rc * d)), kink)
        else:
            L, R = T.split(self.t, t, True)
            tr = T.cat(T.cat(L, kink), R)
        return _norm(self.x0, self.s0, self.v, self.lc, self.rc, tr)

    def add_abs(self, a, w):
        """f + w |x - a|; a negative w takes such a term back out."""
        return self.add_linear(-w, w * a).add_kink(a, 2 * w)

    # ------------------------- the same edits seen from the conjugate side
    def clamp_slopes(self, lo=None, hi=None):
        """The largest convex minorant-in-slope: the infimal convolution of f
        with the support function of [lo, hi].  Slopes below lo are raised to
        lo and slopes above hi lowered to hi."""
        try:
            return self.conj().restrict(lo, hi).conj()
        except ValueError:
            raise ValueError("unbounded below") from None

    def prefix_min(self):
        """y -> min over x <= y of f(x)"""
        return self.clamp_slopes(None, 0)

    def suffix_min(self):
        """y -> min over x >= y of f(x)"""
        return self.clamp_slopes(0, None)

    def window_min(self, a, b):
        """y -> min over a <= z <= b of f(y - z)"""
        if a > b:
            raise ValueError("empty window")
        return self.conj().add_linear(a).add_kink(0, b - a).conj()

    # -------------------------------------------------------------- merging
    def _span(self, A, B):
        """Slope and value at x = A and the edges covering exactly [A, B]."""
        x0, s0, v, t = self.x0, self.s0, self.v, self.t
        if A < x0:
            d = x0 - A
            e = self.lc * d
            sA = s0 - e
            vA = v - s0 * d + _half(e * d)
            t = T.cat(T.single(d, e), t)
        elif A > x0:
            rel = A - x0
            if rel > T.total(t)[0]:
                xe, se, ve = self._end()
                d = A - xe
                sA = se + self.rc * d
                vA = ve + se * d + _half(self.rc * d * d)
                t = None
            else:
                L, t = T.split(t, rel, True)
                l0, l1, lw = T.total(L)
                sA = s0 + l1
                vA = v + s0 * l0 + _half(l0 * l1 - lw)
        else:
            sA, vA = s0, v
        cur = T.total(t)[0]
        need = B - A
        if cur < need:
            d = need - cur
            t = T.cat(t, T.single(d, self.rc * d))
        elif cur > need:
            t = T.split(t, need, True)[0]
        return sA, vA, t

    def add(self, g):
        """The pointwise sum f + g.  O(m log(n/m + 1) + log n) for m <= n edges."""
        f = self
        flo, fhi = f.domain()
        glo, ghi = g.domain()
        lo = max(flo, glo)
        hi = min(fhi, ghi)
        if lo > hi:
            raise ValueError("the sum is +infinity everywhere")
        A = lo if lo != -INF else min(f.x0, g.x0)
        B = hi if hi != INF else max(f._end()[0], g._end()[0])
        sf, vf, tf = f._span(A, B)
        sg, vg, tg = g._span(A, B)
        lc = INF if lo != -INF else f.lc + g.lc
        rc = INF if hi != INF else f.rc + g.rc
        if T.count(tf) < T.count(tg):           # recurse over the smaller polyline
            tf, tg = tg, tf
        return _norm(A, sf + sg, vf + vg, lc, rc, _merge(tf, tg))

    __add__ = add

    def infconv(self, g):
        """The infimal convolution y -> min_x f(x) + g(y - x)."""
        try:
            return self.conj().add(g.conj()).conj()
        except ValueError:
            raise ValueError("unbounded below") from None


def _norm(x0, s0, v, lc, rc, t):
    """Absorb leading and trailing edges that continue a ray."""
    while t is not None:
        a0, a1 = T.first(t)
        if not _col(a0, a1, lc):
            break
        t = T.pop_first(t)[1]
        v = v + s0 * a0 + _half(a0 * a1)
        x0 = x0 + a0
        s0 = s0 + a1
    while t is not None:
        a0, a1 = T.last(t)
        if not _col(a0, a1, rc):
            break
        t = T.pop_last(t)[0]
    return PLQ(x0, s0, v, lc, rc, t)


def _merge(t, s):
    """Vertical sum of two polylines of equal horizontal extent.  The
    recursion follows the shape of s and cuts t to match."""
    if s is None:
        return t
    if t is None:
        return s
    l, r = T._kids(s)
    a0, a1 = s.a0, s.a1
    tl, tr = T.split(t, T.total(l)[0], True)
    left = _merge(tl, l)
    if a0 == 0:                                 # a kink of s
        return T.cat(T.cat(left, T.single(0, a1)), _merge(tr, r))
    tm, tr = T.split(tr, a0, False)
    if a1 != 0:                                 # a quadratic piece of s:
        tm = T.apply(tm, (1, 0, div(a1, a0), 1))    # shear what lies under it
    return T.cat(T.cat(left, tm), _merge(tr, r))
