"""The word graph of the paging theorem (Section 4 of the paper).

Vertices
    ("H", e, j)   0 <= e < nE, 0 <= j <= R     history words
    ("A", e, B)   0 <= e < nE, 0 <= B < N      page words
Edges and weights are exactly those of the proof:
    H(0,0), A(0,B)                      base words
    H(e,0)  <- H(e-1,R)                 ordinary, weight 1
    A(e,B)  <- A(e-1,B), H(e-1,R)       ordinary, weight 1 each
    H(e,j)  <- H(e,j-1)   (weight 1)    history vertex with g = k*sigma
            <- A(e,B) for every page B  (weight g+1)

The local maps F1, F2, G_Y and P_{Y,B} below take explicit arguments only;
they never look at the direct run.
"""

from __future__ import annotations

from functools import lru_cache
from typing import Dict, List, Tuple

from sam import SAM, Paging, run_on_page, record_page, true_records, page_content_at

History = Tuple[int, ...]      # E+1 record patterns (unused slots are 0)
Page = Tuple[int, ...]         # cell contents


class WordGraph:
    def __init__(self, M: SAM, P: Paging, E: int, k: int, nE: int,
                 compare_decoded: bool = False):
        assert E % k == 0 and k >= 1 and nE >= 1
        self.M, self.P, self.E, self.k, self.nE = M, P, E, k, nE
        # compare_decoded=True is a deliberately WRONG variant of the
        # predicates, used only as a negative control in verify.py
        self.compare_decoded = compare_decoded
        self.R = E // k
        self.g = k * M.sigma

    # ------------------------------------------------------------------ local maps
    def base_history(self) -> History:
        return (self.M.enc(self.M.c0, 0, 0),) + (0,) * self.E

    def base_page(self, B: int) -> Page:
        return tuple(self.M.init_cell(a) for a in self.P.cells(B))

    def F1(self, h: History) -> History:
        return (h[self.E],) + (0,) * self.E

    def F2(self, B: int, u: Page, h: History) -> Page:
        for l in range(self.E):
            if record_page(self.M, self.P, h[l]) == B:
                _nx, u = run_on_page(self.M, self.P, B, h[l], u)
        return u

    def split_Y(self, Y: int) -> List[int]:
        s = self.M.sigma
        return [(Y >> (s * (self.k - 1 - i))) & ((1 << s) - 1) for i in range(self.k)]

    def join_Y(self, ys: List[int]) -> int:
        Y = 0
        for y in ys:
            Y = (Y << self.M.sigma) | y
        return Y

    def G(self, j: int, Y: int, h: History) -> History:
        ys = self.split_Y(Y)
        lo = (j - 1) * self.k
        return h[:lo + 1] + tuple(ys) + h[lo + 1 + self.k:]

    def Pred(self, j: int, B: int, Y: int, h: History, u: Page) -> int:
        """P_{Y,B}(h, u) for the history vertex H(e,j).  Compares bit patterns."""
        lo = (j - 1) * self.k
        z = list(h[:lo + 1]) + self.split_Y(Y)
        same = ((lambda a, b: self.M.dec(a) == self.M.dec(b)) if self.compare_decoded
                else (lambda a, b: a == b))
        for l in range(lo + self.k):
            pg = record_page(self.M, self.P, z[l])
            if pg == B:
                nx, u = run_on_page(self.M, self.P, B, z[l], u)
                if l >= lo and not same(nx, z[l + 1]):
                    return 0
            elif pg == -1 and B == 0:
                if l >= lo and not same(z[l + 1], z[l]):
                    return 0
        return 1

    # ------------------------------------------------------------------ semantic values
    def semantic(self):
        """Semantic values of all words, read off from one direct run."""
        M, P, E = self.M, self.P, self.E
        recs, V, _ = true_records(M, P, self.nE * E)
        times = sorted({M.dec(recs[e * E])[1] for e in range(self.nE)})
        snaps: Dict[int, Dict[int, int]] = {}
        mem: Dict[int, int] = {}
        c = M.c0
        for t in range(M.T + 1):
            if t in times:
                snaps[t] = dict(mem)
            if t == M.T:
                break
            a = M.addr(c)
            c, mem[a] = M.step(c, mem.get(a, M.init_cell(a)))
        H: Dict[Tuple[int, int], History] = {}
        A: Dict[Tuple[int, int], Page] = {}
        for e in range(self.nE):
            for j in range(self.R + 1):
                filled = recs[e * E: e * E + j * self.k + 1]
                H[(e, j)] = tuple(filled) + (0,) * (E + 1 - len(filled))
            snap = snaps[M.dec(recs[e * E])[1]]
            for B in range(P.N):
                A[(e, B)] = tuple(snap.get(a, M.init_cell(a)) for a in P.cells(B))
        return H, A, recs, V

    # ------------------------------------------------------------------ evaluation from local maps
    def hist_bits(self, h: History) -> int:
        x = 0
        for p in h:
            x = (x << self.M.sigma) | p
        return x

    def forced_Y(self, j: int, h: History, pages: Dict[int, Page]) -> int:
        """The candidate obtained by sequential forcing (proof of the round lemma)."""
        lo = (j - 1) * self.k
        z = list(h[:lo + 1])
        cur = dict(pages)
        # bring pages up to date with the part of the epoch already in h
        for l in range(lo):
            B = record_page(self.M, self.P, z[l])
            if B >= 0:
                _nx, cur[B] = run_on_page(self.M, self.P, B, z[l], cur[B])
        for l in range(lo, lo + self.k):
            B = record_page(self.M, self.P, z[l])
            if B >= 0:
                nx, cur[B] = run_on_page(self.M, self.P, B, z[l], cur[B])
            else:
                nx = z[l]
            z.append(nx)
        return self.join_Y(z[lo + 1:])

    def evaluate(self, mode: str = "forced"):
        """Bottom-up evaluation using base values and local maps only.

        mode "forced":     the history identity is used with the forced
                           candidate, and all predicates are checked for it.
        mode "exhaustive": the history identity is evaluated literally as a
                           sum over all Y in {0,1}^g in characteristic two;
                           also returns the number of accepted Y per vertex.
        """
        H: Dict[Tuple[int, int], History] = {}
        A: Dict[Tuple[int, int], Page] = {}
        accepted_counts = []
        for e in range(self.nE):
            if e == 0:
                H[(0, 0)] = self.base_history()
                for B in range(self.P.N):
                    A[(0, B)] = self.base_page(B)
            else:
                H[(e, 0)] = self.F1(H[(e - 1, self.R)])
                for B in range(self.P.N):
                    A[(e, B)] = self.F2(B, A[(e - 1, B)], H[(e - 1, self.R)])
            pages = {B: A[(e, B)] for B in range(self.P.N)}
            for j in range(1, self.R + 1):
                h = H[(e, j - 1)]
                if mode == "forced":
                    Y = self.forced_Y(j, h, pages)
                    assert all(self.Pred(j, B, Y, h, pages[B]) for B in range(self.P.N))
                    H[(e, j)] = self.G(j, Y, h)
                else:
                    acc_bits, acc_one, count = 0, 0, 0
                    for Y in range(1 << self.g):
                        if all(self.Pred(j, B, Y, h, pages[B]) for B in range(self.P.N)):
                            acc_bits ^= self.hist_bits(self.G(j, Y, h))
                            acc_one ^= 1
                            count += 1
                    accepted_counts.append(count)
                    if self.compare_decoded:
                        # negative control: carry on with the semantic value
                        H[(e, j)] = self.G(j, self.forced_Y(j, h, pages), h)
                        continue
                    assert acc_one == 1, "augmentation coordinate must be 1"
                    # decode the summed word
                    s = self.M.sigma
                    H[(e, j)] = tuple((acc_bits >> (s * (self.E - i))) & ((1 << s) - 1)
                                      for i in range(self.E + 1))
        return H, A, accepted_counts

    def outcome_from(self, h_last: History):
        """Read the outcome from the semantic value of H(nE-1, R)."""
        c, t, f = self.M.dec(h_last[self.E])
        if not f:
            return ("cap exceeded",)
        return ("done", self.M.halted(c), c)

    # ------------------------------------------------------------------ weights
    def max_weight(self) -> int:
        """Exact maximum weighted dependency path from the root H(nE-1,R)."""
        g, R = self.g, self.R

        @lru_cache(maxsize=None)
        def WH(e: int, j: int) -> int:
            if j == 0:
                return 0 if e == 0 else 1 + WH(e - 1, R)
            return max(1 + WH(e, j - 1), g + 1 + WA(e))

        @lru_cache(maxsize=None)
        def WA(e: int) -> int:
            if e == 0:
                return 0
            return 1 + max(WA(e - 1), WH(e - 1, R))

        import sys
        sys.setrecursionlimit(1000000)
        # fill iteratively to avoid deep recursion
        for e in range(self.nE):
            WA(e)
            for j in range(R + 1):
                WH(e, j)
        return WH(self.nE - 1, R)

    def weight_bound(self) -> int:
        return self.nE * (self.R + self.g + 2)

    def weight_closed_form(self) -> int:
        return self.nE * (self.R + self.g + 1) - 1


def parameters(d: int, sigma: int, Vhat: int):
    """The parameter choice of Theorem 4.1: returns (m, k, R, E, nE)."""
    m = d // sigma - 2
    assert m >= 4, "need d >= 6*sigma"
    import math
    k = math.isqrt(m)
    R = m // k
    E = k * R
    nE = -(-Vhat // E)
    return m, k, R, E, nE
