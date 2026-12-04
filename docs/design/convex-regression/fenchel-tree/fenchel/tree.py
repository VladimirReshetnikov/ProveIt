"""Persistent sequence of plane vectors with lazy linear maps.

The sequence is the list of edge vectors of a monotone polyline (every vector
has non-negative coordinates and is non-zero).  It is kept in a path-copying
AVL tree, one vector per node, augmented with

    D = (D0, D1)   the sum of the vectors of the subtree,
    W              the Levy area of the subtree: sum over i < j of det(d_i, d_j),
                   i.e. twice the signed area between the polyline and its chord.

A linear map M with non-negative entries acts on a whole subtree in O(1):
D -> M D, W -> det(M) W, and the map is left pending for the children.  A map
with non-positive entries is read as the point reflection of the polyline
followed by |M|: the vectors become |M| d in *reversed* order, so D -> |M| D,
W -> -det(M) W and the two children change places.  The sign of the pending
matrix is therefore the reversal flag, and composing matrices composes both.

Everything is pure: functions return new trees and never modify a node.
"""

from fractions import Fraction

ALLOC = [0]             # nodes allocated (instrumentation)
VISIT = [0]             # nodes inspected by read-only walks (instrumentation)


def div(a, b):
    """Exact a / b, staying in the integers when possible."""
    if isinstance(a, int) and isinstance(b, int):
        return a // b if a % b == 0 else Fraction(a, b)
    r = a / b
    if type(r) is Fraction and r.denominator == 1:
        return r.numerator
    return r


class Node:
    __slots__ = ("l", "r", "h", "c", "a0", "a1", "D0", "D1", "W", "M")

    def __init__(self, l, a0, a1, r, M=None):
        ALLOC[0] += 1
        self.l = l
        self.r = r
        self.a0 = a0
        self.a1 = a1
        self.M = M                      # pending map for the children, or None
        if l is None:
            hl = cl = 0
            x0 = x1 = w = 0
        else:
            hl, cl, x0, x1, w = l.h, l.c, l.D0, l.D1, l.W
        w += x0 * a1 - x1 * a0          # det(D_left, a)
        x0 += a0
        x1 += a1
        if r is None:
            hr = cr = 0
        else:
            hr, cr = r.h, r.c
            w += r.W + x0 * r.D1 - x1 * r.D0
            x0 += r.D0
            x1 += r.D1
        self.h = (hl if hl > hr else hr) + 1
        self.c = cl + cr + 1
        self.D0 = x0
        self.D1 = x1
        self.W = w


def _compose(m, n):
    """Matrix product m * n (apply n first); None is the identity."""
    if n is None:
        return m
    if m is None:
        return n
    a, b, c, d = m
    e, f, g, h = n
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def apply(t, m):
    """The subtree t with the linear map m applied (see module docstring).  O(1)."""
    if t is None or m is None:
        return t
    a, b, c, d = m
    ALLOC[0] += 1
    n = Node.__new__(Node)
    n.h = t.h
    n.c = t.c
    a0 = a * t.a0 + b * t.a1
    a1 = c * t.a0 + d * t.a1
    D0 = a * t.D0 + b * t.D1
    D1 = c * t.D0 + d * t.D1
    W = (a * d - b * c) * t.W
    if a0 < 0 or a1 < 0:                # non-positive map: reversal
        n.l = t.r
        n.r = t.l
        n.a0, n.a1, n.D0, n.D1, n.W = -a0, -a1, -D0, -D1, -W
    else:
        n.l = t.l
        n.r = t.r
        n.a0, n.a1, n.D0, n.D1, n.W = a0, a1, D0, D1, W
    n.M = _compose(m, t.M)
    return n


def _view(t, m):
    """t seen through an outer map m, without allocating:
    (left child, a0, a1, right child, map still to be applied to the children)."""
    if m is None:
        return t.l, t.a0, t.a1, t.r, t.M
    a0 = m[0] * t.a0 + m[1] * t.a1
    a1 = m[2] * t.a0 + m[3] * t.a1
    cm = _compose(m, t.M)
    if a0 < 0 or a1 < 0:
        return t.r, -a0, -a1, t.l, cm
    return t.l, a0, a1, t.r, cm


def _meas(c, cm):
    """(D0, D1, W) of the subtree c seen through the map cm."""
    if c is None:
        return 0, 0, 0
    if cm is None:
        return c.D0, c.D1, c.W
    e0 = cm[0] * c.D0 + cm[1] * c.D1
    e1 = cm[2] * c.D0 + cm[3] * c.D1
    w = (cm[0] * cm[3] - cm[1] * cm[2]) * c.W
    if e0 < 0 or e1 < 0:
        return -e0, -e1, -w
    return e0, e1, w


def _kids(t):
    """Children of t with the pending map applied."""
    if t.M is None:
        return t.l, t.r
    return apply(t.l, t.M), apply(t.r, t.M)


def _h(t):
    return 0 if t is None else t.h


def count(t):
    return 0 if t is None else t.c


def single(a0, a1):
    return Node(None, a0, a1, None)


# ------------------------------------------------------------------ balance
def _rot_left(l, a0, a1, r):
    """Node(l, a, r) rotated left; r is non-empty."""
    rl, rr = _kids(r)
    return Node(Node(l, a0, a1, rl), r.a0, r.a1, rr)


def _rot_right(l, a0, a1, r):
    ll, lr = _kids(l)
    return Node(ll, l.a0, l.a1, Node(lr, a0, a1, r))


def join(l, a0, a1, r):
    """Concatenate l, the vector (a0, a1) and r.  O(|h(l) - h(r)| + 1)."""
    hl, hr = _h(l), _h(r)
    if hl > hr + 1:
        ll, lr = _kids(l)
        if _h(lr) <= hr + 1:
            t = Node(lr, a0, a1, r)
            if t.h <= _h(ll) + 1:
                return Node(ll, l.a0, l.a1, t)
            tl, tr = t.l, t.r                       # t is fresh: no pending map
            return _rot_left(ll, l.a0, l.a1, _rot_right(tl, t.a0, t.a1, tr))
        t = join(lr, a0, a1, r)
        if t.h <= _h(ll) + 1:
            return Node(ll, l.a0, l.a1, t)
        return _rot_left(ll, l.a0, l.a1, t)
    if hr > hl + 1:
        rl, rr = _kids(r)
        if _h(rl) <= hl + 1:
            t = Node(l, a0, a1, rl)
            if t.h <= _h(rr) + 1:
                return Node(t, r.a0, r.a1, rr)
            return _rot_right(_rot_left(t.l, t.a0, t.a1, t.r), r.a0, r.a1, rr)
        t = join(l, a0, a1, rl)
        if t.h <= _h(rr) + 1:
            return Node(t, r.a0, r.a1, rr)
        return _rot_right(t, r.a0, r.a1, rr)
    return Node(l, a0, a1, r)


def pop_first(t):
    """(first vector, rest)."""
    l, r = _kids(t)
    if l is None:
        return (t.a0, t.a1), r
    v, l2 = pop_first(l)
    return v, join(l2, t.a0, t.a1, r)


def pop_last(t):
    """(rest, last vector)."""
    l, r = _kids(t)
    if r is None:
        return l, (t.a0, t.a1)
    r2, v = pop_last(r)
    return join(l, t.a0, t.a1, r2), v


def first(t):
    """First vector, without allocating."""
    m = None
    while True:
        l, a0, a1, r, m = _view(t, m)
        if l is None:
            return a0, a1
        t = l


def last(t):
    m = None
    while True:
        l, a0, a1, r, m = _view(t, m)
        if r is None:
            return a0, a1
        t = r


def cat(a, b):
    """Concatenate two polylines, merging the two vectors at the seam when
    they are collinear, so that no two neighbours ever point the same way."""
    if a is None:
        return b
    if b is None:
        return a
    u = last(a)
    w = first(b)
    if u[0] * w[1] - u[1] * w[0] == 0:
        a2, u = pop_last(a)
        w, b2 = pop_first(b)
        return join(a2, u[0] + w[0], u[1] + w[1], b2)
    a2, u = pop_last(a)
    return join(a2, u[0], u[1], b)


def split(t, pos, v_left):
    """Cut the polyline at horizontal offset ``pos`` (0 <= pos).

    Returns (L, R) with D0(L) = min(pos, D0(t)).  An edge that crosses the cut
    is divided proportionally.  A vertical edge standing exactly at the cut
    goes to L if ``v_left`` and to R otherwise.
    """
    if t is None:
        return None, None
    l, r = _kids(t)
    a0, a1 = t.a0, t.a1
    x = 0 if l is None else l.D0                # offset where this edge starts
    if pos < x or (pos == x and not v_left):
        ll, lr = split(l, pos, v_left)
        return ll, join(lr, a0, a1, r)
    if pos == x:                                # and v_left
        if a0 == 0:                             # vertical edge at the cut
            rl, rr = split(r, 0, True)
            return join(l, a0, a1, rl), rr
        return l, join(None, a0, a1, r)
    if pos < x + a0:                            # strictly inside this edge
        d = pos - x
        e = div(a1 * d, a0)
        return join(l, d, e, None), join(None, a0 - d, a1 - e, r)
    rl, rr = split(r, pos - x - a0, v_left)
    return join(l, a0, a1, rl), rr


def walk(t, pos, incl):
    """Measure of the longest prefix that stays at horizontal offset <= pos.

    ``incl`` decides a vertical edge standing exactly at ``pos``: taken if
    True (the point where the polyline *leaves* x = pos), not taken if False
    (where it *arrives*).  Returns (D0, D1, W, edge) where ``edge`` is the
    vector of the edge the walk stopped inside, or None.  No allocation.
    """
    p0 = p1 = w = 0
    m = None
    steps = 0
    while t is not None:
        steps += 1
        l, a0, a1, r, cm = _view(t, m)
        l0, l1, lw = _meas(l, cm)
        if p0 + l0 > pos or (p0 + l0 == pos and not incl and l is not None):
            # (second case: the left subtree may end with vertical edges
            # standing at pos, which an arriving prefix must leave out)
            t = l
            m = cm
            continue
        w += lw + p0 * l1 - p1 * l0             # take the whole left subtree
        p0 += l0
        p1 += l1
        if a0 == 0:
            if p0 < pos or (incl and p0 == pos):
                w += p0 * a1
                p1 += a1
            else:
                VISIT[0] += steps
                return p0, p1, w, None
        elif p0 + a0 <= pos:
            w += p0 * a1 - p1 * a0
            p0 += a0
            p1 += a1
        else:
            VISIT[0] += steps
            return p0, p1, w, ((a0, a1) if p0 < pos else None)
        t = r
        m = cm
    VISIT[0] += steps
    return p0, p1, w, None


def total(t):
    """(D0, D1, W) of a whole tree."""
    if t is None:
        return 0, 0, 0
    return t.D0, t.D1, t.W


def vectors(t):
    """All edge vectors in order.  O(n)."""
    out = []

    def rec(t, m):
        if t is None:
            return
        l, a0, a1, r, cm = _view(t, m)
        rec(l, cm)
        out.append((a0, a1))
        rec(r, cm)
    rec(t, None)
    return out


def from_vectors(vs):
    """Balanced tree from a list of vectors.  O(n)."""
    def build(lo, hi):
        if lo >= hi:
            return None
        mid = (lo + hi) // 2
        return Node(build(lo, mid), vs[mid][0], vs[mid][1], build(mid + 1, hi))
    return build(0, len(vs))


def check(t):
    """Verify balance, augmentation and the sign discipline of pending maps.
    Returns the list of vectors."""
    def rec(t, m):
        if t is None:
            return 0, []
        if t.M is not None:
            pos = all(x >= 0 for x in t.M)
            neg = all(x <= 0 for x in t.M)
            assert pos or neg, "pending map of mixed sign"
            assert t.M[0] * t.M[3] != t.M[1] * t.M[2], "singular pending map"
        l, a0, a1, r, cm = _view(t, m)
        hl, vl = rec(l, cm)
        hr, vr = rec(r, cm)
        assert abs(hl - hr) <= 1, "AVL balance"
        assert t.h == max(hl, hr) + 1, "height"
        assert a0 >= 0 and a1 >= 0 and (a0 > 0 or a1 > 0), "edge vector"
        vs = vl + [(a0, a1)] + vr
        w = c0 = c1 = 0
        for v in vs:
            w += c0 * v[1] - c1 * v[0]
            c0 += v[0]
            c1 += v[1]
        assert _meas(t, m) == (c0, c1, w), "augmentation"
        assert t.c == len(vs), "count"
        return t.h, vs
    return rec(t, None)[1]
