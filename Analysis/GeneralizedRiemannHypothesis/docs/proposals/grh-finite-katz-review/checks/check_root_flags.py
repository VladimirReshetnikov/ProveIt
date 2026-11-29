#!/usr/bin/env python3
"""Exhaustive rank-two test of descent of invariant lines and marked torus embeddings."""
import itertools
import json


def check(p):
    # For p=2 take u²=u+1, for p=3 take u²=-1. Encode a+bu by a+p*b.
    q = p * p
    c, d = (1, 1) if p == 2 else (2, 0)
    a = list(range(q))
    prime = range(p)
    add = [[((x % p + y % p) % p) + p * ((x // p + y // p) % p) for y in a] for x in a]
    mul = [[((x % p * (y % p) + c * (x // p) * (y // p)) % p)
            + p * (((x % p) * (y // p) + (x // p) * (y % p) + d * (x // p) * (y // p)) % p)
            for y in a] for x in a]
    neg = [next(y for y in a if add[x][y] == 0) for x in a]
    inv = [0] + [next(y for y in a if mul[x][y] == 1) for x in a[1:]]
    sigma = list(a)
    for x in a:
        z = 1
        for _ in range(p):
            z = mul[z][x]
        sigma[x] = z

    # Row-major 2x2 matrices.
    identity = (1, 0, 0, 1)
    def mm(x, y):
        return tuple(add[mul[x[i]][y[j]]][mul[x[i + 1]][y[j + 2]]]
                     for i in (0, 2) for j in (0, 1))
    def scale(z, x):
        return tuple(mul[z][t] for t in x)
    def plus(x, y):
        return tuple(add[s][t] for s, t in zip(x, y))
    def conj(x):
        return tuple(sigma[t] for t in x)
    def det(x):
        return add[mul[x[0]][x[3]]][neg[mul[x[1]][x[2]]]]
    def inverse(x):
        return scale(inv[det(x)], (x[3], neg[x[1]], neg[x[2]], x[0]))
    def acts_line(x, v):
        s, t = v
        w = (add[mul[x[0]][s]][mul[x[1]][t]], add[mul[x[2]][s]][mul[x[3]][t]])
        return scale(inv[w[0] or w[1]], w)
    gl0 = [x for x in itertools.product(prime, repeat=4) if det(x)]
    lines = [(1, t) for t in a] + [(0, 1)]
    # The regular representation of F_{p^2} has a marked generator satisfying T²=dT+c.
    # Over F_{p²} its two distinct eigenvalues must *both* occur, so exclude scalar matrices.
    embeddings = [t for t in itertools.product(a, repeat=4)
                  if mm(t,t) == plus(scale(d,t),scale(c,identity))
                  and not (t[0] == t[3] and t[1] == t[2] == 0)]
    assert len(embeddings) == q * (q + 1)
    assert len([t for t in embeddings if conj(t) == t]) == p * (p - 1)
    roots = line_checks = torus_checks = 0
    for g in gl0:
        roots_g = [x for x in set(plus(scale(z,identity),scale(w,g))
                                    for z,w in itertools.product(a, repeat=2)) if mm(x,conj(x)) == g]
        assert roots_g
        for x in roots_g:
            roots += 1
            xi = inverse(x)
            for v in lines:
                assert (acts_line(x,conj(v)) == v) == (conj(v) == v and acts_line(g,v) == v)
                line_checks += 1
            for t in embeddings:
                assert (mm(mm(x,conj(t)),xi) == t) == (conj(t) == t and mm(g,t) == mm(t,g))
                torus_checks += 1
    return dict(base_field=p, extension_field=q, matrices=len(gl0), roots=roots,
                line_checks=line_checks, marked_torus_checks=torus_checks)

if __name__ == '__main__':
    print(json.dumps([check(2), check(3)], indent=2))
