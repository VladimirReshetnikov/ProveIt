"""
uncross.py -- reference implementation for
"Uncrossing wires with few cut types".

Objects
-------
k wires with exponents t = (t_1..t_k)  (wire i has dimension 2^{n t_i + o(n)}).
A *pattern* is a tuple eps in {+1,0,-1}^k, read up to a global sign; it encodes
the cut of the 2k terminals that puts X_i^{+} and X_i^{-} on opposite sides in
the orientation eps_i (eps_i = 0: both terminals of wire i on the same side).

Three computations:

  vector exponents   ||sum_i eps_i t_i u_i||           (vector model, Theorem 5.1)
  SDP bound          max_G min_eps (eps t)^T G (eps t)/w_eps   (Proposition 5.3)
  schemes            cross / tie recursions giving explicit decompositions built
                     from two-term crossings ("fusion schemes"); `best_scheme`
                     searches them and `eval_scheme` replays a found scheme.
  piece game         strategies built from simultaneous pieces (Section 3):
                     `PieceGame` estimates their value numerically.

Only numpy is needed, plus cvxpy for the SDP functions.
"""
import itertools
import math

import numpy as np


# ----------------------------------------------------------------------------
# patterns and families
# ----------------------------------------------------------------------------
def normalize(eps):
    """Representative of a pattern up to global sign (first nonzero entry +1)."""
    eps = tuple(int(e) for e in eps)
    for e in eps:
        if e != 0:
            return eps if e > 0 else tuple(-x for x in eps)
    return eps


def full_family(k):
    """All 2^(k-1) cuts separating every wire."""
    return [(1,) + r for r in itertools.product((1, -1), repeat=k - 1)]


def planar_family(k):
    """The k cuts of k concurrent coplanar wires by lines through the centre."""
    return [normalize(tuple([-1] * j + [1] * (k - j))) for j in range(k)]


def even_family(k):
    """Cuts with prod(eps) = +1 (k even)."""
    return [e for e in full_family(k) if np.prod(e) == 1]


def block_family(blocks, k):
    """Wires in the same block always keep the same relative orientation."""
    fam = []
    for signs in itertools.product((1, -1), repeat=len(blocks) - 1):
        signs = (1,) + signs
        e = [0] * k
        for s, b in zip(signs, blocks):
            for i in b:
                e[i] = s
        fam.append(normalize(e))
    return fam


def sylvester_family(m):
    """The 2^m rows of the Sylvester Hadamard matrix, as patterns on 2^m wires:
    (1, r_1) x (1, r_2) x ... x (1, r_m) (Kronecker), r in {+1,-1}^m."""
    fam = []
    for r in itertools.product((1, -1), repeat=m):
        row = (1,)
        for x in r:                       # later factors act on larger blocks
            row = row + tuple(x * y for y in row)
        fam.append(normalize(row))
    return fam


def four_wire_classes():
    """Representatives of the 15 classes of nonempty families of separating cuts of
    four wires under permutations of the wires and reversals of their orientation.
    Returns a list of (family, orbit_size)."""
    k = 4
    cuts = full_family(k)
    idx = {c: i for i, c in enumerate(cuts)}
    group = [(p, f) for p in itertools.permutations(range(k))
             for f in itertools.product((1, -1), repeat=k) if f[0] == 1]

    def canon(fam):
        best = None
        for p, f in group:
            img = tuple(sorted(idx[normalize(tuple(f[i] * e[p[i]] for i in range(k)))] for e in fam))
            if best is None or img < best:
                best = img
        return best

    orbits = {}
    for m in range(1, 9):
        for sub in itertools.combinations(range(8), m):
            c = canon([cuts[i] for i in sub])
            orbits[c] = orbits.get(c, 0) + 1
    return [([cuts[i] for i in rep], size)
            for rep, size in sorted(orbits.items(), key=lambda kv: (len(kv[0]), kv[0]))]


def separating_at_least(k, a):
    """All ternary patterns separating at least a wires."""
    fam = set()
    for e in itertools.product((1, 0, -1), repeat=k):
        if sum(1 for x in e if x) >= a:
            fam.add(normalize(e))
    return sorted(fam)


# ----------------------------------------------------------------------------
# the vector model
# ----------------------------------------------------------------------------
def vector_sum(t, U, eps):
    """V_eps = sum_i eps_i t_i u_i  (U: k x d array of unit rows)."""
    return (np.asarray(eps, float) * np.asarray(t, float)) @ np.asarray(U, float)


def vector_exponents(t, U, fam):
    """Exponent ||V_eps|| for each pattern of fam."""
    return {normalize(e): float(np.linalg.norm(vector_sum(t, U, e))) for e in fam}


def random_units(k, d, rng):
    U = rng.normal(size=(k, d))
    return U / np.linalg.norm(U, axis=1, keepdims=True)


def caterpillar_recursion(t, U, order):
    """Run the two-term crossing recursion (vector model) numerically.

    Wires are merged in the given order.  A branch is a pair (pattern, a, V)
    where a is the exponent produced by the two-wire crossing lemma,
        a_new^2 = a^2 + t_j^2 + 2 s g a t_j,   g = <V, u_j>/|V|,
    and V is only used to choose g.  Returns {pattern: exponent}.
    """
    k = len(t)
    first = order[0]
    e0 = [0] * k
    e0[first] = 1
    branches = [(tuple(e0), float(t[first]), t[first] * np.asarray(U[first], float))]
    for j in order[1:]:
        new = []
        for e, a, V in branches:
            nV = np.linalg.norm(V)
            g = float(V @ U[j]) / nV if nV > 1e-300 else 0.0
            for s in (1, -1):
                e2 = list(e)
                e2[j] = s
                a2 = math.sqrt(max(a * a + t[j] ** 2 + 2 * s * g * a * t[j], 0.0))
                new.append((tuple(e2), a2, V + s * t[j] * np.asarray(U[j], float)))
        branches = new
    return {normalize(e): a for e, a, _ in branches}


# ----------------------------------------------------------------------------
# SDP bound (needs cvxpy)
# ----------------------------------------------------------------------------
def sdp_primal(t, fam, w=None, solver=None):
    """max mu  s.t.  G psd, diag G = 1, (eps t)^T G (eps t) >= mu w_eps.
    Returns (mu, G, pi) with pi the multipliers of the cut constraints."""
    import cvxpy as cp
    k = len(t)
    w = [1.0] * len(fam) if w is None else list(w)
    G = cp.Variable((k, k), PSD=True)
    mu = cp.Variable()
    cons = [cp.diag(G) == 1]
    cut_cons = []
    for e, we in zip(fam, w):
        v = np.asarray(e, float) * np.asarray(t, float)
        c = cp.sum(cp.multiply(np.outer(v, v), G)) >= mu * we
        cut_cons.append(c)
        cons.append(c)
    prob = cp.Problem(cp.Maximize(mu), cons)
    prob.solve(solver=solver or cp.CLARABEL)
    pi = np.array([float(c.dual_value) for c in cut_cons])
    return float(mu.value), np.asarray(G.value), pi


def sdp_dual(t, fam, w=None, solver=None):
    """min sum(y)  s.t.  Diag(y) - sum_eps pi_eps (eps t)(eps t)^T psd,
    pi >= 0, sum_eps pi_eps w_eps = 1.   Returns (value, pi, y)."""
    import cvxpy as cp
    k = len(t)
    w = [1.0] * len(fam) if w is None else list(w)
    pi = cp.Variable(len(fam), nonneg=True)
    y = cp.Variable(k)
    M = 0
    for j, e in enumerate(fam):
        v = np.asarray(e, float) * np.asarray(t, float)
        M = M + pi[j] * np.outer(v, v)
    cons = [cp.diag(y) - M >> 0, pi @ np.asarray(w, float) == 1]
    prob = cp.Problem(cp.Minimize(cp.sum(y)), cons)
    prob.solve(solver=solver or cp.CLARABEL)
    return float(prob.value), np.asarray(pi.value), np.asarray(y.value)


def certified_lower(t, fam, G, w=None):
    """Rigorous value of a primal point: project G to a correlation matrix
    (clip eigenvalues, rescale the diagonal) and return min_eps kappa_eps/w."""
    w = [1.0] * len(fam) if w is None else list(w)
    G = (G + G.T) / 2
    lam, Q = np.linalg.eigh(G)
    G = (Q * np.clip(lam, 0, None)) @ Q.T
    d = np.sqrt(np.diag(G))
    G = G / np.outer(d, d)
    vals = []
    for e, we in zip(fam, w):
        v = np.asarray(e, float) * np.asarray(t, float)
        vals.append(float(v @ G @ v) / we)
    return min(vals), G


def certified_upper(t, fam, pi, y, w=None):
    """Rigorous value of a dual point: renormalise pi, then shift y so that
    Diag(y) - M_pi is psd; returns sum(y)."""
    w = [1.0] * len(fam) if w is None else list(w)
    pi = np.clip(pi, 0, None)
    pi = pi / float(pi @ np.asarray(w, float))
    k = len(t)
    M = np.zeros((k, k))
    for p, e in zip(pi, fam):
        v = np.asarray(e, float) * np.asarray(t, float)
        M += p * np.outer(v, v)
    lam_min = np.linalg.eigvalsh(np.diag(y) - M)[0]
    y = y + max(0.0, -lam_min) + 1e-12
    return float(np.sum(y)), pi, y


# ----------------------------------------------------------------------------
# schemes: explicit decompositions built from "cross" and "tie"
# ----------------------------------------------------------------------------
# A group is (pattern, a): pattern is a tuple of (wire, sign) pairs sorted by
# wire with the first sign +1; a is the rank exponent of the virtual wire.
# A state is a tuple of groups covering all wires.
#   tie(g, h, s):    one child, pattern g + s*h, exponent a + b
#   cross(g, h, c):  two children, patterns g + h and g - h, exponents
#                    sqrt(a^2 + b^2 +- 2 c a b), -1 <= c <= 1   (two-term crossing, Section 3)
# A leaf is a single group whose pattern must belong to the family.

def _merge(pg, ph, s):
    d = dict(pg)
    for i, x in ph:
        d[i] = s * x
    items = sorted(d.items())
    if items[0][1] < 0:
        items = [(i, -x) for i, x in items]
    return tuple(items)


class SchemeSearch:
    """Numerical search for good schemes for a family of fully separating cuts."""

    def __init__(self, t, fam, w=None, bisect=22):
        self.t = [float(x) for x in t]
        self.k = len(t)
        self.fam = [normalize(e) for e in fam]
        assert all(all(x != 0 for x in e) for e in self.fam)
        w = [1.0] * len(fam) if w is None else list(w)
        self.w = {e: float(x) for e, x in zip(self.fam, w)}
        self.bisect = bisect
        self._feas = {}

    def feasible(self, pats):
        """Is there a family member agreeing with every group up to its sign?"""
        key = tuple(sorted(pats))
        r = self._feas.get(key)
        if r is None:
            r = False
            for e in self.fam:
                ok = True
                for p in pats:
                    same = all(e[i] == x for i, x in p)
                    opp = all(e[i] == -x for i, x in p)
                    if not (same or opp):
                        ok = False
                        break
                if ok:
                    r = True
                    break
            self._feas[key] = r
        return r

    def _leaf_weight(self, pat):
        e = normalize(tuple(x for _, x in pat))
        return self.w.get(e)

    def solve(self, state):
        """Return (value, scheme); value = max over leaves of exponent^2 / w."""
        if len(state) == 1:
            (pat, a), = state
            return a * a / self._leaf_weight(pat), ('leaf', pat, a)
        best = (math.inf, None)
        n = len(state)
        for gi in range(n):
            for hi in range(gi + 1, n):
                (pg, a), (ph, b) = state[gi], state[hi]
                rest = tuple(state[m] for m in range(n) if m not in (gi, hi))
                rest_p = [p for p, _ in rest]
                pp, pm = _merge(pg, ph, 1), _merge(pg, ph, -1)
                fp = self.feasible(rest_p + [pp])
                fm = self.feasible(rest_p + [pm])
                for s, f, p in ((1, fp, pp), (-1, fm, pm)):
                    if f:
                        v, sub = self.solve(rest + ((p, a + b),))
                        if v < best[0]:
                            best = (v, ('tie', pg, ph, s, sub))
                if fp and fm:
                    S = a * a + b * b

                    def kids(c):
                        vp, sp = self.solve(rest + ((pp, math.sqrt(max(S + 2 * c * a * b, 0.0))),))
                        vm, sm = self.solve(rest + ((pm, math.sqrt(max(S - 2 * c * a * b, 0.0))),))
                        return vp, vm, sp, sm

                    if n == 2:
                        wp, wm = self._leaf_weight(pp), self._leaf_weight(pm)
                        c = 0.0 if a * b == 0 else S * (wp - wm) / (2 * a * b * (wp + wm))
                        cands = [max(-1.0, min(1.0, c))]
                    else:
                        lo, hi = -1.0, 1.0
                        for _ in range(self.bisect):
                            mid = (lo + hi) / 2
                            vp, vm, _, _ = kids(mid)
                            if vp > vm:
                                hi = mid
                            else:
                                lo = mid
                        cands = [lo, hi]
                    for c in cands:
                        vp, vm, sp, sm = kids(c)
                        v = max(vp, vm)
                        if v < best[0]:
                            best = (v, ('cross', pg, ph, c, sp, sm))
        return best

    def run(self):
        state = tuple((((i, 1),), self.t[i]) for i in range(self.k))
        return self.solve(state)


def best_scheme(t, fam, w=None, bisect=22):
    """Best scheme found: returns (mu, scheme) with mu = max_eps rho_eps^2 / w_eps."""
    return SchemeSearch(t, fam, w, bisect).run()


def eval_scheme(t, scheme):
    """Independent evaluation of a scheme: replay it from the wires and return
    {pattern: exponent} (maximum over the leaves with that pattern)."""
    k = len(t)
    groups = {(((i, 1),)): float(t[i]) for i in range(k)}
    out = {}

    def rec(groups, node):
        if node[0] == 'leaf':
            assert len(groups) == 1
            (pat, a), = groups.items()
            assert pat == node[1]
            e = normalize(tuple(x for _, x in pat))
            out[e] = max(out.get(e, 0.0), a)
            return
        if node[0] == 'tie':
            _, pg, ph, s, sub = node
            g = dict(groups)
            a, b = g.pop(pg), g.pop(ph)
            g[_merge(pg, ph, s)] = a + b
            rec(g, sub)
            return
        _, pg, ph, c, sp, sm = node
        assert -1.0 <= c <= 1.0
        g = dict(groups)
        a, b = g.pop(pg), g.pop(ph)
        for s, sub in ((1, sp), (-1, sm)):
            g2 = dict(g)
            g2[_merge(pg, ph, s)] = math.sqrt(max(a * a + b * b + 2 * s * c * a * b, 0.0))
            rec(g2, sub)

    rec(groups, scheme)
    return out


# ----------------------------------------------------------------------------
# the piece game: strategies built from simultaneous pieces
# ----------------------------------------------------------------------------
class PieceGame:
    """Numerical value of strategies built from simultaneous pieces.

    A group is a tuple of representations ((pattern, q), ...), q = squared rank
    exponent, with one or two entries.  Moves: choose two groups and one
    representation (pattern, a), (pattern', b) of each, then either
      tie(sign):  one-representation group with q = (sqrt a + sqrt b)^2, or
      simcross:   for every y in [-(a+b), a+b] there is a piece with the two
                  representations (same orientation, a+b+y), (opposite, a+b-y).
    The value of a single remaining group is its cheapest representation whose
    pattern lies in the family; the parameter y is chosen adversarially.
    The supremum over y is taken on a grid with local refinement, so the returned
    number is a LOWER estimate of the value of the best strategy; it is used for
    exploration only (rigorous values are derived by hand in the paper)."""

    def __init__(self, t, fam, grid=9, refine=3):
        self.t = [float(x) for x in t]
        self.k = len(t)
        self.famset = {normalize(e) for e in fam}
        self.grid, self.refine = grid, refine
        self._feas = {}

    def _feasible(self, pat):
        r = self._feas.get(pat)
        if r is None:
            r = any(all(e[i] == x for i, x in pat) or all(e[i] == -x for i, x in pat) for e in self.famset)
            self._feas[pat] = r
        return r

    def solve(self, state):
        if len(state) == 1:
            vals = [q for p, q in state[0] if normalize(tuple(x for _, x in p)) in self.famset]
            return min(vals) if vals else math.inf
        best = math.inf
        n = len(state)
        for gi in range(n):
            for hj in range(gi + 1, n):
                rest = tuple(state[m] for m in range(n) if m not in (gi, hj))
                for (pg, a) in state[gi]:
                    for (ph, b) in state[hj]:
                        pp, pm = _merge(pg, ph, 1), _merge(pg, ph, -1)
                        fp, fm = self._feasible(pp), self._feasible(pm)
                        q_tie = (math.sqrt(a) + math.sqrt(b)) ** 2
                        for f, p in ((fp, pp), (fm, pm)):
                            if f and q_tie < best:
                                best = min(best, self.solve(rest + (((p, q_tie),),)))
                        if not (fp or fm):
                            continue
                        S = a + b

                        def val(y):
                            reps = tuple(r for r, f in (((pp, max(S + y, 0.0)), fp),
                                                        ((pm, max(S - y, 0.0)), fm)) if f)
                            return self.solve(rest + (reps,))

                        lo_, hi_, worst = -S, S, 0.0
                        for _ in range(self.refine + 1):
                            xs = np.linspace(lo_, hi_, self.grid)
                            vs = [val(y) for y in xs]
                            j = int(np.argmax(vs))
                            worst = max(worst, vs[j])
                            if worst >= best:
                                break
                            lo_, hi_ = xs[max(j - 1, 0)], xs[min(j + 1, len(xs) - 1)]
                        best = min(best, worst)
        return best

    def run(self):
        return self.solve(tuple((((((i, 1),)), self.t[i] ** 2),) for i in range(self.k)))


# ----------------------------------------------------------------------------
# two wires: the exact region
# ----------------------------------------------------------------------------
def two_wire_achievable(t1, t2, rp, rm):
    """Membership of (rho_+, rho_-) in the closed two-wire region."""
    S = t1 * t1 + t2 * t2
    return rp >= t1 + t2 or rm >= t1 + t2 or rp * rp + rm * rm >= 2 * S


def two_wire_excluded_by_vectors(t1, t2, rp, rm, grid=20001):
    """Is there g in [-1,1] with rho_+^2 < S + 2 g t1 t2 and rho_-^2 < S - 2 g t1 t2 ?"""
    S = t1 * t1 + t2 * t2
    g = np.linspace(-1, 1, grid)
    return bool(np.any((rp * rp < S + 2 * g * t1 * t2) & (rm * rm < S - 2 * g * t1 * t2)))


# ----------------------------------------------------------------------------
# fermion state counts used by the imported crossing construction
# ----------------------------------------------------------------------------
def fermion_counts(Hmax):
    """D[H] = number of finite subsets I of {0,1,2,...} with
    sum_{i in I} (i + 1/2) <= H, for integer H = 0..Hmax (exact integers)."""
    N = 2 * Hmax                       # twice the energy: distinct odd parts
    ways = [0] * (N + 1)
    ways[0] = 1
    for part in range(1, N + 1, 2):
        for s in range(N, part - 1, -1):
            ways[s] += ways[s - part]
    cum, D = 0, []
    for s in range(N + 1):
        cum += ways[s]
        if s % 2 == 0:
            D.append(cum)
    return D
