"""Reference implementation of Persistent Mosaic Gram (PMG).

The immutable tree, sampled-prefix reduction, and sparse-anchor algorithm are
implemented. ExplicitGrid is a correctness backend, NOT the fast thin-product
oracle of Alman--Vassilevska Williams. Python integers are not a word RAM.
"""
from dataclasses import dataclass
from typing import Optional, Callable

Label = tuple[int, int, int]  # base row, multiplier, intercept


@dataclass(slots=True)
class Work:
    visits: int = 0
    oracle_calls: int = 0
    scanned_coordinates: int = 0
    shared_core_stops: int = 0
    unchanged_anchor_stops: int = 0


class ExplicitGrid:
    """Small-instance backend: materializes all sampled Gram entries."""
    def __init__(self, rows, modulus, grid):
        self.table = {}
        n = len(rows)
        for t in grid:
            if t == 0:
                continue
            for i in range(n):
                for j in range(i, n):
                    v = sum(rows[i][k] * rows[j][k] for k in range(t)) % modulus
                    self.table[t, i, j] = v

    def prefix(self, i, j, t):
        return 0 if t == 0 else self.table[t, min(i, j), max(i, j)]


class ScanningGrid:
    """Zero-table correctness backend; calls internally scan the full prefix."""
    def __init__(self, rows, modulus, grid):
        self.rows, self.modulus = rows, modulus

    def prefix(self, i, j, t):
        return sum(self.rows[i][k] * self.rows[j][k] for k in range(t)) % self.modulus


@dataclass(frozen=True, slots=True, eq=False)
class Core:
    l: int
    r: int
    row: Optional[int]
    s: int
    z: int
    left: Optional['View'] = None
    right: Optional['View'] = None


@dataclass(frozen=True, slots=True, eq=False)
class View:
    core: Core
    a: int = 1
    b: int = 0


@dataclass(frozen=True, slots=True, eq=False)
class Version:
    owner: 'MosaicGram'
    root: View
    anchor: Label


class MosaicGram:
    def __init__(self, rows, modulus, spacing, backend=ExplicitGrid, oracle_cost=1):
        if modulus < 2 or not rows or not rows[0]:
            raise ValueError('nonempty dictionary and modulus >= 2 required')
        self.p = modulus
        self.rows = tuple(tuple(x % modulus for x in row) for row in rows)
        self.d = len(self.rows[0])
        if any(len(row) != self.d for row in self.rows):
            raise ValueError('ragged dictionary')
        if not 1 <= spacing <= self.d or oracle_cost < 1:
            raise ValueError('bad spacing or oracle cost')
        self.spacing, self.oracle_cost = spacing, oracle_cost
        grid = tuple(range(0, self.d, spacing)) + (self.d,)
        self.oracle = backend(self.rows, modulus, grid)
        def prefix(row, square):
            out = [0]
            for x in row:
                out.append((out[-1] + (x*x if square else x)) % self.p)
            return tuple(out)
        self.sums = tuple(prefix(row, False) for row in self.rows)
        self.squares = tuple(prefix(row, True) for row in self.rows)

    def _check(self, v):
        if v.owner is not self:
            raise ValueError('foreign dictionary')

    def _range(self, l, r):
        if not 0 <= l <= r <= self.d:
            raise IndexError('invalid half-open interval')

    def _label(self, i, a, b):
        if not 0 <= i < len(self.rows):
            raise IndexError('invalid base row')
        a, b = a % self.p, b % self.p
        return (i if a else 0, a, b)

    def _effective(self, v):
        c = v.core
        if v.a == 0:
            return (0, 0, v.b)
        if c.row is not None:
            return self._label(c.row, v.a, v.b)
        return None

    def _base_moments(self, i, l, r):
        return ((self.sums[i][r]-self.sums[i][l]) % self.p,
                (self.squares[i][r]-self.squares[i][l]) % self.p)

    def _uniform(self, l, r, label):
        i, a, b = label
        s, z = self._base_moments(i, l, r)
        return View(Core(l, r, i, s, z), a, b)

    def _transform(self, v, a, b):
        return View(v.core, a*v.a % self.p, (a*v.b+b) % self.p)

    def _tag_label(self, label, a, b):
        i, c, e = label
        return self._label(i, a*c, a*e+b)

    def _moment_formula(self, s, z, n, a, b):
        return ((a*s+b*n) % self.p,
                (a*a*z+2*a*b*s+b*b*n) % self.p)

    def _whole_moments(self, v):
        c = v.core
        return self._moment_formula(c.s, c.z, c.r-c.l, v.a, v.b)

    def _split(self, v):
        c = v.core
        assert c.r-c.l > 1
        m = (c.l+c.r)//2
        label = self._effective(v)
        if label is not None:
            return self._uniform(c.l, m, label), self._uniform(m, c.r, label)
        assert c.left is not None and c.right is not None
        return self._transform(c.left, v.a, v.b), self._transform(c.right, v.a, v.b)

    def _join(self, l, r, x, y):
        lab = self._effective(x)
        if lab is not None and lab == self._effective(y):
            return self._uniform(l, r, lab)
        sx, zx = self._whole_moments(x)
        sy, zy = self._whole_moments(y)
        return View(Core(l, r, None, (sx+sy) % self.p, (zx+zy) % self.p, x, y))

    def base(self, i):
        lab = self._label(i, 1, 0)
        return Version(self, self._uniform(0, self.d, lab), lab)

    def paint(self, v, l, r, i, a=1, b=0):
        self._check(v); self._range(l, r)
        lab = self._label(i, a, b)
        if l == r:
            return v
        def rec(x):
            c = x.core
            if r <= c.l or c.r <= l:
                return x
            if l <= c.l and c.r <= r:
                return self._uniform(c.l, c.r, lab)
            u, w = self._split(x)
            return self._join(c.l, c.r, rec(u), rec(w))
        return Version(self, rec(v.root), lab if (l,r)==(0,self.d) else v.anchor)

    def set(self, v, k, value):
        return self.paint(v, k, k+1, 0, 0, value)

    def affine(self, v, l, r, a, b):
        self._check(v); self._range(l, r)
        a, b = a % self.p, b % self.p
        if l == r or (a,b) == (1,0):
            return v
        def rec(x):
            c = x.core
            if r <= c.l or c.r <= l:
                return x
            if l <= c.l and c.r <= r:
                return self._transform(x, a, b)
            u,w = self._split(x)
            return self._join(c.l, c.r, rec(u), rec(w))
        anchor = self._tag_label(v.anchor, a, b) if (l,r)==(0,self.d) else v.anchor
        return Version(self, rec(v.root), anchor)

    def copy(self, dest, src, l, r):
        self._check(dest); self._check(src); self._range(l,r)
        if l == r:
            return dest
        if (l,r) == (0,self.d):
            return src
        def rec(x,y):
            c = x.core
            if r <= c.l or c.r <= l:
                return x
            if l <= c.l and c.r <= r:
                return y
            xl,xr = self._split(x); yl,yr = self._split(y)
            return self._join(c.l,c.r,rec(xl,yl),rec(xr,yr))
        return Version(self,rec(dest.root,src.root),dest.anchor)

    def get(self, v, k):
        self._check(v); self._range(k,k+1)
        x = v.root
        while True:
            label = self._effective(x)
            if label is not None:
                i,a,b = label
                return (a*self.rows[i][k]+b) % self.p
            u,w = self._split(x)
            x = u if k < u.core.r else w

    def moments(self, v, l=0, r=None):
        self._check(v)
        r = self.d if r is None else r
        self._range(l,r)
        if l == r:
            return (0,0)
        def rec(x):
            c = x.core
            lo,hi = max(l,c.l), min(r,c.r)
            if lo >= hi:
                return (0,0)
            if (lo,hi) == (c.l,c.r):
                return self._whole_moments(x)
            lab = self._effective(x)
            if lab is not None:
                i,a,b = lab; s,z = self._base_moments(i,lo,hi)
                return self._moment_formula(s,z,hi-lo,a,b)
            u,w = self._split(x)
            s,z = rec(u); t,h = rec(w)
            return ((s+t) % self.p, (z+h) % self.p)
        return rec(v.root)

    def _gram(self,i,j,l,r,work):
        if i == j:
            return self._base_moments(i,l,r)[1]
        def scan(a,b):
            work.scanned_coordinates += b-a
            return sum(self.rows[i][k]*self.rows[j][k] for k in range(a,b))
        def pref(t):
            if t == 0:
                return 0
            work.oracle_calls += 1
            return self.oracle.prefix(i,j,t)
        b = self.spacing
        u = min(self.d, ((l+b-1)//b)*b)
        v = self.d if r == self.d else (r//b)*b
        if u >= v or r-l <= (u-l)+(r-v)+2*self.oracle_cost:
            return scan(l,r) % self.p
        return (pref(v)-pref(u)+scan(l,u)+scan(v,r)) % self.p

    def _label_dot(self,x,y,l,r,work):
        i,a,b = x; j,c,e = y
        s,_ = self._base_moments(i,l,r); t,_ = self._base_moments(j,l,r)
        gram = self._gram(i,j,l,r,work) if a*c % self.p else 0
        return (a*c*gram+a*e*s+b*c*t+b*e*(r-l)) % self.p

    def dot(self, x, y, l=0, r=None, *, work=None, sparse=False):
        self._check(x); self._check(y)
        r = self.d if r is None else r
        self._range(l,r)
        work = Work() if work is None else work
        if l == r:
            return 0
        ax,ay = x.anchor,y.anchor
        def rec(u,v):
            work.visits += 1
            c = u.core
            lo,hi = max(l,c.l),min(r,c.r)
            if lo >= hi:
                return 0
            lu,lv = self._effective(u),self._effective(v)
            if lu is not None and lv is not None:
                if sparse:
                    if lu == ax and lv == ay:
                        work.unchanged_anchor_stops += 1
                        return 0
                    return (self._label_dot(lu,lv,lo,hi,work)-
                            self._label_dot(ax,ay,lo,hi,work)) % self.p
                return self._label_dot(lu,lv,lo,hi,work)
            if not sparse and (lo,hi) == (c.l,c.r):
                if c is v.core:
                    work.shared_core_stops += 1
                    return (u.a*v.a*c.z+(u.a*v.b+u.b*v.a)*c.s+u.b*v.b*(hi-lo)) % self.p
                if u.a == 0:
                    return u.b*self._whole_moments(v)[0] % self.p
                if v.a == 0:
                    return v.b*self._whole_moments(u)[0] % self.p
            ul,ur = self._split(u); vl,vr = self._split(v)
            return (rec(ul,vl)+rec(ur,vr)) % self.p
        ans = rec(x.root,y.root)
        if sparse:
            ans += self._label_dot(ax,ay,l,r,work)
        return ans % self.p
