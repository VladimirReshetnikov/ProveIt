#!/usr/bin/env python3
"""Exact verifier for the branch-and-bound certificate of the tetrahedral enclosure bound.

Standard library only; integer (dyadic) arithmetic only; no floating point is used in any check.

Usage:  python3 verify_certificate.py [certificate.bin.xz]

Statement verified (Proposition "finite certificate" of the paper).  Let TAU = TAU_NUM/TAU_DEN and
R = 1 + RLM1.  For EVERY real configuration

    a_0 >= a_1 >= a_2 >= 0,   a_0 + a_1 + a_2 >= 3/2,
    xi[l][i]  (l in {0,1,2}, i in {0,1,2,3}, i != l)  with
        -a_i <= xi[l][i] <= 1  (i < 3),     -a_2 <= xi[l][3] <= 1,
        xi[l][0] + ... + xi[l][3] (i != l) = 1 + a_l,

at least one of the following holds:
    (L)  a_0 + a_1 + a_2 >= R - 1;
    (S)  there are a special index m in {0,1,2,3} and admissible points q_x (x != m), each of which is
         a contact point c_x (x<3), a vertex v_w (w != x) or a midpoint (c_x+v_w)/2 (x<3), such that all six
         numbers G_xy = z_y(q_x) - z_y(q_y) are >= 0 and
               T = G_jk G_kl G_lj + G_jl G_lk G_kj >= TAU.
Here z(c_x) = (xi[x][.] with z_x = -a_x) and z(v_w) = e_w.

The certificate is a binary tree of boxes written in pre-order.  A token < 9 bisects the current box in
that variable; other tokens are leaf claims, each of which is re-proved here in exact arithmetic on the
whole box (after the same sound interval contraction that the search used).
"""
import sys, lzma, struct, time

TAU_NUM, TAU_DEN = 6, 5          # overwritten from the certificate header
RLM1_NUM, RLM1_DEN = 35, 16      # R - 1 (dyadic)
NOPT = 7
SC = 1 << 40                      # one unit; all box endpoints are integers in units of 2^-40


def fidx(l, i):
    k = i if i < l else i - 1
    return 3 + 2 * l + k


def contract(lo, hi, rl):
    """Sound interval contraction. Returns (status, ext); status 0 feasible, 1 empty, 2 'L' leaf."""
    ONE = SC
    for _ in range(3):
        for l in range(3):
            if lo[l] < 0:
                lo[l] = 0
        if hi[1] > hi[0]: hi[1] = hi[0]
        if hi[2] > hi[1]: hi[2] = hi[1]
        if lo[1] < lo[2]: lo[1] = lo[2]
        if lo[0] < lo[1]: lo[0] = lo[1]
        shi = hi[0] + hi[1] + hi[2]
        for l in range(3):
            nl = (3 * ONE) // 2 - (shi - hi[l])
            if lo[l] < nl: lo[l] = nl
        for l in range(3):
            for i in range(3):
                if i != l:
                    v = fidx(l, i)
                    if hi[v] > ONE: hi[v] = ONE
                    if lo[v] < -hi[i]: lo[v] = -hi[i]
                    if lo[i] < -hi[v]: lo[i] = -hi[v]
        for l in range(3):
            v0 = 3 + 2 * l; v1 = v0 + 1
            up = ONE + hi[l] + hi[2]
            if lo[v0] < lo[l] - hi[v1]: lo[v0] = lo[l] - hi[v1]
            if lo[v1] < lo[l] - hi[v0]: lo[v1] = lo[l] - hi[v0]
            if hi[v0] > up - lo[v1]: hi[v0] = up - lo[v1]
            if hi[v1] > up - lo[v0]: hi[v1] = up - lo[v0]
            if hi[l] > hi[v0] + hi[v1]: hi[l] = hi[v0] + hi[v1]
        for v in range(9):
            if lo[v] > hi[v]:
                return 1, None
    if lo[0] + lo[1] + lo[2] >= rl:
        return 2, None
    # extended intervals: xlo[l][y], xhi[l][y] bound z_y(c_l)
    xlo = [[0] * 4 for _ in range(3)]; xhi = [[0] * 4 for _ in range(3)]
    for l in range(3):
        slo = shi = 0
        for i in range(3):
            if i != l:
                v = fidx(l, i)
                xlo[l][i] = lo[v]; xhi[l][i] = hi[v]; slo += lo[v]; shi += hi[v]
        dl = ONE + lo[l] - shi; dh = ONE + hi[l] - slo
        if dl < -hi[2]: dl = -hi[2]
        if dh > ONE: dh = ONE
        xlo[l][3] = dl; xhi[l][3] = dh
        xlo[l][l] = -hi[l]; xhi[l][l] = -lo[l]
    return 0, (xlo, xhi)


def othv(x, k):
    return k if k < x else k + 1


def zrange2(ext, x, o, y):
    """Twice the lower/upper bound of z_y(q) for role x with option o (integers)."""
    if 1 <= o <= 3:
        w = othv(x, o - 1)
        e = 2 * SC if w == y else 0
        return e, e
    xlo, xhi = ext
    clo = xlo[x][y]; chi = xhi[x][y]
    if o == 0:
        return 2 * clo, 2 * chi
    w = othv(x, o - 4)
    e = SC if w == y else 0
    return clo + e, chi + e


def strat_ok(ext, s, tau_num, tau_den):
    n3 = NOPT ** 3
    m, r = divmod(s, n3)
    if not (0 <= m <= 3):
        return False
    o = (r // (NOPT * NOPT), (r // NOPT) % NOPT, r % NOPT)
    t = [i for i in range(4) if i != m]
    for x in range(3):
        if t[x] == 3 and not (1 <= o[x] <= 3):
            return False
    G = [[0] * 3 for _ in range(3)]
    for x in range(3):
        for y in range(3):
            if x != y:
                lo2, _ = zrange2(ext, t[x], o[x], t[y])
                _, dhi2 = zrange2(ext, t[y], o[y], t[y])
                g = lo2 - dhi2
                if g < 0:
                    return False
                G[x][y] = g
    T8 = G[0][1] * G[1][2] * G[2][0] + G[0][2] * G[2][1] * G[1][0]     # = 8 * SC^3 * (lower bound of T)
    return tau_den * T8 >= tau_num * 8 * SC ** 3


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "certificate.bin.xz"
    t0 = time.time()
    raw = lzma.open(path, "rb").read()
    magic, tau_num, tau_den, rl_num, rl_den, nopt, ntok = struct.unpack("<8sqqqqqq", raw[:56])
    assert magic == b"TETCERT1" and nopt == NOPT
    assert rl_den > 0 and (rl_den & (rl_den - 1)) == 0 and SC % rl_den == 0
    rl = rl_num * (SC // rl_den)
    toks = struct.unpack("<%dH" % ntok, raw[56:56 + 2 * ntok])
    assert len(raw) == 56 + 2 * ntok
    lo0 = [0, 0, 0] + [-4 * SC] * 6
    hi0 = [4 * SC] * 9
    stack = [(lo0, hi0)]
    pos = 0; n_s = n_l = n_e = n_int = 0
    while stack:
        lo, hi = stack.pop()
        lo = lo[:]; hi = hi[:]
        assert pos < ntok, "certificate ended early"
        tok = toks[pos]; pos += 1
        st, ext = contract(lo, hi, rl)
        if tok == 60000:
            assert st == 1, "claimed empty box is not empty"; n_e += 1
        elif tok == 60001:
            assert st == 2, "claimed L-leaf fails"; n_l += 1
        elif tok >= 1000:
            assert st == 0 and strat_ok(ext, tok - 1000, tau_num, tau_den), "strategy leaf fails at token %d" % (pos - 1)
            n_s += 1
        else:
            assert st == 0 and 0 <= tok < 9, "bad split token"
            s = lo[tok] + hi[tok]
            assert s % 2 == 0, "non-dyadic midpoint"
            mid = s // 2
            lo2 = lo[:]; hi1 = hi[:]
            hi1[tok] = mid; lo2[tok] = mid
            stack.append((lo2, hi))          # right child (visited second)
            stack.append((lo, hi1))          # left child (visited first)
            n_int += 1
    assert pos == ntok, "unused tokens"
    R_num = rl_num + rl_den; R_den = rl_den
    # R^3 <= 27 * TAU  (so that T >= TAU gives r >= R)
    assert R_num ** 3 * tau_den <= 27 * tau_num * R_den ** 3
    print("certificate file          :", path)
    print("TAU                       : %d/%d" % (tau_num, tau_den))
    print("R = 1 + (R-1)             : %d/%d = %.10f" % (R_num, R_den, R_num / R_den))
    print("check R^3 <= 27 TAU       : %d/%d <= %d/%d  OK" % (R_num ** 3, R_den ** 3, 27 * tau_num, tau_den))
    print("internal nodes            :", n_int)
    print("leaves: strategy (S)      :", n_s)
    print("leaves: L >= R            :", n_l)
    print("leaves: empty box         :", n_e)
    from fractions import Fraction
    ub = Fraction(27 * R_den, R_num)
    print("consequence               : r >= %d/%d, hence m(K)/|K| <= 27/R = %s = %.12f" % (R_num, R_den, ub, float(ub)))
    print("elapsed seconds           : %.1f" % (time.time() - t0))
    print("ALL EXACT CERTIFICATE CHECKS PASSED")


if __name__ == "__main__":
    main()
