#!/usr/bin/env python3
"""Exact noncommutative checks of the scalar Schur replacement on S_3.

This is a finite-model orientation/integrability-free check, not a proof of the
locally compact group theorem. Haar measure is normalized counting measure.
Only Python's standard library is needed; Gaussian rationals are pairs of
fractions. The examples intentionally have e*x=x but usually x*e != x.
"""

from fractions import Fraction as Q
from itertools import permutations
import json
import random


class C(tuple):
    def __new__(cls, r=0, i=0):
        if isinstance(r, C):
            return r
        return tuple.__new__(cls, (Q(r), Q(i)))
    def __add__(self, other):
        o = C(other)
        return C(self[0] + o[0], self[1] + o[1])
    __radd__ = __add__
    def __neg__(self):
        return C(-self[0], -self[1])
    def __sub__(self, other):
        return self + -C(other)
    def __rsub__(self, other):
        return C(other) + -self
    def __mul__(self, other):
        o = C(other)
        return C(self[0]*o[0] - self[1]*o[1],
                 self[0]*o[1] + self[1]*o[0])
    __rmul__ = __mul__
    def __truediv__(self, n):
        return C(self[0]/Q(n), self[1]/Q(n))
    def conj(self):
        return C(self[0], -self[1])
    def norm_sq(self):
        return self[0]**2 + self[1]**2


G = tuple(permutations(range(3)))
one = (0, 1, 2)
N = len(G)


def mul(g, h):
    return tuple(g[h[i]] for i in range(3))


def inv(g):
    return tuple(g.index(i) for i in range(3))


def conv(f, h):
    return {g: sum((f[t] * h[mul(inv(t), g)] for t in G), C())/N
            for g in G}


def star(f):
    return {g: f[inv(g)].conj() for g in G}


def scale(a, f):
    return {g: a*f[g] for g in G}


def inner(f, h):
    return sum((f[g].conj()*h[g] for g in G), C())/N


def norm_sq(f):
    return sum((f[g].norm_sq() for g in G), Q())/N


def action(g, v):
    return tuple(v[inv(g)[i]] for i in range(3))


def main():
    rng = random.Random(20261128)
    v = (1, -1, 0)
    # d=2, ||v||^2=2, so e(g)=2 <v,P_g v>/||v||^2.
    e = {g: C(sum(v[i]*action(g, v)[i] for i in range(3))) for g in G}
    d = Q(2)
    assert e[one] == C(d)
    assert star(e) == e
    assert conv(e, e) == e
    assert norm_sq(e) == d

    swap = (1, 0, 2)
    subgroup = (one, swap)
    remaining = set(G)
    quotient_reps = []
    while remaining:
        g = min(remaining)
        quotient_reps.append(g)
        remaining.difference_update(mul(s, g) for s in subgroup)
    assert len(quotient_reps) == 3
    for g in G:
        assert e[mul(swap, g)] == -e[g]
    quotient_q = sum((5*e[g].norm_sq() for g in quotient_reps), Q())/3
    assert quotient_q == 10
    # F=(e,2e) transforms by the nontrivial character of S=<swap>.
    for a in G:
        for b in G:
            coefficient = sum((5*e[mul(y, a)].conj()*e[mul(y, b)]
                               for y in quotient_reps), C())/3
            assert coefficient == (quotient_q/d)*e[mul(inv(a), b)]

    checked = 0
    noncentral = 0
    saturated = 0
    for trial in range(32):
        h = {g: C(rng.randrange(-4, 5), rng.randrange(-4, 5)) for g in G}
        z = {g: C(rng.randrange(-4, 5), rng.randrange(-4, 5)) for g in G}
        x = conv(e, h)
        if trial == 0:
            x = {g: C() for g in G}
        if trial == 1:
            z = star(x)
        c = norm_sq(x)/d
        assert conv(e, x) == x
        assert conv(x, star(x)) == scale(c, e)
        Z = conv(x, z)
        W = conv(star(x), Z)
        t = norm_sq(Z)
        assert conv(e, Z) == Z
        assert inner(z, W) == C(t)
        assert norm_sq(W) == c*t
        assert t <= c*norm_sq(z)
        if conv(x, e) != x:
            noncentral += 1
        if t == c*norm_sq(z) and t > 0:
            saturated += 1
        # Vector-valued F(g)=P_g v. It has F*e=F and q=||F||^2=2.
        q = Q(0)
        output_norm = Q(0)
        for i in range(3):
            Fi = {g: C(action(g, v)[i]) for g in G}
            assert conv(Fi, e) == Fi
            q += norm_sq(Fi)
            output_norm += norm_sq(conv(Fi, Z))
        assert q == 2
        assert output_norm == q/d*t
        quotient_output_norm = Q(0)
        for factor in (1, 2):
            Fi = scale(factor, e)
            FiZ = conv(Fi, Z)
            quotient_output_norm += sum((FiZ[g].norm_sq()
                                         for g in quotient_reps), Q())/3
        assert quotient_output_norm == quotient_q/d*t
        checked += 1

    assert noncentral > 0, "Examples must expose left/right orientation errors"
    assert saturated > 0, "Include an exact positive equality case"

    # Ordinary self-adjoint idempotence is insufficient: the identity of the
    # convolution algebra is not a minimal idempotent.
    identity_kernel = {g: C(N if g == one else 0) for g in G}
    constant = {g: C(1) for g in G}
    assert star(identity_kernel) == identity_kernel
    assert conv(identity_kernel, identity_kernel) == identity_kernel
    assert conv(identity_kernel, constant) == constant
    bad_left = norm_sq(conv(constant, constant))
    bad_right = norm_sq(constant)/N*norm_sq(constant)
    assert bad_left == 1 and bad_right == Q(1, 6) and bad_left > bad_right
    print(json.dumps({
        "group": "S3", "haar": "normalized counting measure", "trials": checked,
        "left_ideal_not_right_ideal_cases": noncentral,
        "positive_equality_cases": saturated,
        "zero_case": True,
        "nontrivial_quotient": {
            "subgroup": "S=<swap(0,1)>", "coset_count": 3,
            "function": "F=(e,2e)", "squared_norm_q": str(quotient_q),
            "coefficient_pairs_checked": 36,
            "transfer_identity_cases": checked
        },
        "bare_idempotent_counterexample": {
            "kernel": "6*delta_identity", "x": "1", "z": "1",
            "left_hand_side": str(bad_left), "proposed_right_hand_side": str(bad_right),
            "conclusion": "The rank-one corner assumption is essential."
        },
        "checks": ["e=e*=e*e", "e*x=x", "x*x*=c*e", "<z,W>=||Z||^2",
                   "||W||^2=c*||Z||^2", "scalar Schur inequality",
                   "vector-valued exact transfer norm",
                   "nontrivial quotient coefficient and transfer identities"],
        "status": "all exact rational checks passed"
    }, indent=2))


if __name__ == "__main__":
    main()
