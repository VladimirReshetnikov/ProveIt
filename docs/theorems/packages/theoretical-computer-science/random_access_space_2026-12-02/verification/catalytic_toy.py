"""A toy implementation of the register procedure behind the imported lemma.

The paper uses the weighted-path evaluation lemma of the catalogued
manuscript 137.1 as an imported input and does not re-prove it.  Appendix A of
the paper recalls, for orientation, how such a procedure can be organised.
This file implements that outline over GF(8) for words of width d = 2 and
checks, on random word graphs with base, ordinary and history vertices,

  (1) the contract   R_t <- R_t + lambda * (v(V), 1),  every other register
      restored, from ARBITRARY initial register contents, for history
      vertices whose predicates are arbitrary tables with a unique accepted
      guess at the semantic arguments only, and
  (2) that the suspended data along the recursion is what the edge weights
      of the lemma charge for: the largest total weight of simultaneously
      suspended calls equals the weighted path length W(V).

It is a consistency test of the mechanism on toy sizes.  It is not a proof
of the lemma and says nothing about its polylogarithmic factors.
"""

from __future__ import annotations

import itertools
import random
import sys

# ----------------------------------------------------------------- GF(8)
MOD = 0b1011
EXP, LOG = [0] * 14, [0] * 8
x = 1
for i in range(7):
    EXP[i] = EXP[i + 7] = x
    LOG[x] = i
    x <<= 1
    if x & 8:
        x ^= MOD


def mul(a: int, b: int) -> int:
    return 0 if a == 0 or b == 0 else EXP[LOG[a] + LOG[b]]


def inv(a: int) -> int:
    return EXP[(7 - LOG[a]) % 7]


def weights(L: int):
    """Top-coefficient weights on the points S_L = {0,..,L}: for every
    homogeneous Q of degree L,  sum_s w(s) Q(a + s v) = Q(v)."""
    assert L + 1 <= 8
    out = []
    for s in range(L + 1):
        p = 1
        for u in range(L + 1):
            if u != s:
                p = mul(p, s ^ u)
        out.append(inv(p))
    return out


D = 2                       # word width
WORDS = list(itertools.product((0, 1), repeat=D))


def basis(u, z):
    """B_u(z) = prod_c (z_c if u_c else z_* + z_c), homogeneous of degree D."""
    p = 1
    for c in range(D):
        p = mul(p, z[c] if u[c] else z[D] ^ z[c])
    return p


def ext_scalar(f, zs):
    """Homogeneous lookup extension of f : (words)^a -> {0,1} at field vectors."""
    total = 0
    for us in itertools.product(WORDS, repeat=len(zs)):
        if f(*us):
            p = 1
            for u, z in zip(us, zs):
                p = mul(p, basis(u, z))
            total ^= p
    return total


def ext_word(f, zs):
    """Extension of the augmented word-valued map  us -> (f(us), 1)."""
    out = [ext_scalar(lambda *us, c=c: f(*us)[c], zs) for c in range(D)]
    last = 1
    for z in zs:
        for _ in range(D):
            last = mul(last, z[D])
    return out + [last]


# ----------------------------------------------------------------- word graphs
class Vertex:
    def __init__(self, kind, **kw):
        self.kind = kind
        self.__dict__.update(kw)


class Machine:
    """Three registers in F^{D+1}; Add(V, lam, t) with instrumentation."""

    def __init__(self, vertices, rng):
        self.V = vertices
        self.R = [[rng.randrange(8) for _ in range(D + 1)] for _ in range(3)]
        self.max_suspended = 0
        self.calls = 0

    def add_vec(self, t, lam, vec):
        self.R[t] = [r ^ mul(lam, v) for r, v in zip(self.R[t], vec)]

    def Add(self, v, lam, t, suspended=0):
        self.calls += 1
        node = self.V[v]
        if node.kind == "base":
            self.max_suspended = max(self.max_suspended, suspended)
            self.add_vec(t, lam, list(node.value) + [1])
            return
        if node.kind == "ord":
            deps = node.deps
            regs = [j for j in range(3) if j != t][:len(deps)]
            L = D * len(deps)
            for s, w in enumerate(weights(L)):
                for U, j in zip(deps, regs):
                    self.Add(U, s, j, suspended + 1)
                val = ext_word(node.f, [self.R[j] for j in regs])
                self.add_vec(t, mul(lam, w), val)
                for U, j in zip(deps, regs):
                    self.Add(U, s, j, suspended + 1)          # characteristic two: -s = s
            return
        # history vertex
        jH, jA = [j for j in range(3) if j != t]
        N, g = len(node.A), node.g
        LH = (N + 1) * D
        wd = weights(D)
        for mu, wmu in enumerate(weights(LH)):
            self.Add(node.H, mu, jH, suspended + 1)
            z = list(self.R[jH])
            for Y in itertools.product((0, 1), repeat=g):
                prod = 1
                for i, Ai in enumerate(node.A):
                    ci = 0
                    for s, ws in enumerate(wd):
                        self.Add(Ai, s, jA, suspended + g + 1)
                        ci ^= mul(ws, ext_scalar(lambda h, a, i=i, Y=Y: node.P(Y, i, h, a),
                                                 [z, self.R[jA]]))
                        self.Add(Ai, s, jA, suspended + g + 1)
                    prod = mul(prod, ci)
                if prod:
                    val = ext_word(lambda h, Y=Y: node.G(Y, h), [z])
                    self.add_vec(t, mul(mul(lam, wmu), prod), val)
            self.Add(node.H, mu, jH, suspended + 1)


def random_graph(rng, shape):
    """Random word graph; returns (vertices, semantic values).

    shape: list of kinds for the non-base vertices, in dependency order.
    At a history vertex the predicates P_{Y,i} are ARBITRARY random tables,
    patched only at the semantic arguments so that exactly one guess Y* is
    accepted there.  Away from the semantic arguments any number of guesses
    may be accepted, as the lemma allows.
    """
    V, val = [], []
    for _ in range(3):
        value = tuple(rng.randrange(2) for _ in range(D))
        V.append(Vertex("base", value=value))
        val.append(value)
    for kind in shape:
        n = len(V)
        if kind == "ord":
            a = rng.choice((1, 2))
            deps = [rng.randrange(n) for _ in range(a)]
            table = {us: tuple(rng.randrange(2) for _ in range(D))
                     for us in itertools.product(WORDS, repeat=a)}
            V.append(Vertex("ord", deps=deps, f=lambda *us, table=table: table[us]))
            val.append(table[tuple(val[u] for u in deps)])
        else:
            N = rng.choice((1, 2))
            g = rng.choice((1, 2))
            H = rng.randrange(n)
            A = [rng.randrange(n) for _ in range(N)]
            guesses = list(itertools.product((0, 1), repeat=g))
            Pt = {(Y, i, h, a): rng.randrange(2)
                  for Y in guesses for i in range(N) for h in WORDS for a in WORDS}
            Gt = {(Y, h): tuple(rng.randrange(2) for _ in range(D))
                  for Y in guesses for h in WORDS}
            h0 = val[H]
            Ystar = rng.choice(guesses)
            for Y in guesses:                       # patch at the semantic arguments
                if Y == Ystar:
                    for i in range(N):
                        Pt[(Y, i, h0, val[A[i]])] = 1
            for Y in guesses:
                if Y != Ystar:
                    i = rng.randrange(N)                # one rejecting page word
                    Pt[(Y, i, h0, val[A[i]])] = 0
            V.append(Vertex("hist", H=H, A=A, g=g,
                            P=lambda Y, i, h, a, Pt=Pt: Pt[(Y, i, h, a)],
                            G=lambda Y, h, Gt=Gt: Gt[(Y, h)]))
            passing = [Y for Y in guesses
                       if all(Pt[(Y, i, h0, val[A[i]])] for i in range(N))]
            assert passing == [Ystar]
            val.append(Gt[(Ystar, h0)])
    return V, val


def path_weight(V):
    W = []
    for node in V:
        if node.kind == "base":
            W.append(0)
        elif node.kind == "ord":
            W.append(1 + max(W[u] for u in node.deps))
        else:
            W.append(max(1 + W[node.H], max(node.g + 1 + W[a] for a in node.A)))
    return W


def main(quick=False):
    rng = random.Random(137)
    shapes = [["ord"], ["hist"], ["ord", "ord"], ["ord", "hist"], ["hist", "ord"],
              ["ord", "ord", "hist"], ["hist", "hist"], ["hist", "ord", "hist"],
              ["ord", "hist", "hist"]]
    reps = 2 if quick else 6
    tested = 0
    for shape in shapes:
        for _ in range(reps):
            V, val = random_graph(rng, shape)
            W = path_weight(V)
            root = len(V) - 1
            for _trial in range(2):
                M = Machine(V, rng)
                before = [list(r) for r in M.R]
                lam, t = rng.randrange(1, 8), rng.randrange(3)
                M.Add(root, lam, t)
                expect = [list(r) for r in before]
                expect[t] = [r ^ mul(lam, v) for r, v in zip(before[t], list(val[root]) + [1])]
                assert M.R == expect, ("contract violated", shape)
                assert M.max_suspended == W[root], ("stack weight", M.max_suspended, W[root])
                tested += 1
    print(f"   {tested} runs on {len(shapes) * reps} random word graphs over GF(8), d = {D}, with"
          " arbitrary predicates")
    print("   (unique accepted guess only at the semantic arguments): contract holds from"
          " arbitrary registers;")
    print("   largest suspended weight equals W(V) in every run")


if __name__ == "__main__":
    main("--quick" in sys.argv)
