"""Finite approximate-zero witness from certified rational boundary dominance.

Values are rational pairs. The input sampler has a mathematical contract:
sample(w, eta) returns a Gaussian rational within eta of f(w). The caller
supplies a Lipschitz bound on the square and a valid dominance ratio on the
circle. The function verifies the boundary winding on its actual samples and
finds a triangle by rational hull tests. No path is chosen in an infinite tree.
"""
from fractions import Fraction as Q
from disk_certificate import circle_grid, ceil_rational, pair_power
from attachment_evaluator import ZERO, ONE, c, add, sub, scale, mul, l1, linf


def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


def contains_origin(vertices):
    u, v, w = vertices
    signs = [cross(u, v), cross(v, w), cross(w, u)]
    area = sum(signs)
    if area:
        return all(s >= 0 for s in signs) if area > 0 else all(s <= 0 for s in signs)
    for a, b in ((u, v), (v, w), (w, u)):
        if cross(a, b) == 0 and a[0]*b[0] + a[1]*b[1] <= 0:
            return True
    return False


def midpoint(u, v):
    return scale(add(u, v), Q(1, 2))


def subdivide(triangle):
    u, v, w = triangle
    a, b, c0 = midpoint(u, v), midpoint(v, w), midpoint(w, u)
    return ((u, a, c0), (a, v, b), (c0, b, w), (a, b, c0))


def descend(triangle, levels):
    if levels == 0:
        yield triangle
    else:
        for child in subdivide(triangle):
            yield from descend(child, levels - 1)


def crossing_number(loop):
    total = 0
    for u, v in zip(loop, loop[1:] + loop[:1]):
        determinant = cross(u, v)
        if not determinant and u[0]*v[0] + u[1]*v[1] <= 0:
            raise ValueError("sampled boundary meets zero")
        if u[1] <= 0 < v[1] and determinant > 0:
            total += 1
        elif v[1] <= 0 < u[1] and determinant < 0:
            total -= 1
    return total


def witness(sample, lipschitz, coefficient, order, ratio, epsilon):
    lipschitz, ratio, epsilon = map(Q, (lipschitz, ratio, epsilon))
    if not (0 <= ratio < 1 and 0 < epsilon <= 1 and lipschitz >= 0
            and order >= 1 and linf(coefficient) > 0):
        raise ValueError("invalid bounds")
    margin = (1-ratio)*linf(coefficient)
    panels = max(2, 1 + ceil_rational(8*(lipschitz+order*l1(coefficient))/margin))
    eta = min(margin, epsilon)/8
    levels, diameter = 0, Q(2)
    while lipschitz * diameter > epsilon/2:
        diameter /= 2
        levels += 1
    corners = list(circle_grid(panels))
    # Each chord has 2**levels equally spaced boundary vertices at this depth.
    pieces = 1 << levels
    loop = []
    for u, v in zip(corners, corners[1:] + corners[:1]):
        for i in range(pieces):
            loop.append(sample(add(u, scale(sub(v, u), Q(i, pieces))), eta))
    if crossing_number(loop) != order:
        raise ValueError("boundary winding disagrees with the supplied certificate")
    for u, v in zip(corners, corners[1:] + corners[:1]):
        for vertices in descend((ZERO, u, v), levels):
            values = tuple(sample(w, eta) for w in vertices)
            if contains_origin(values):
                w = vertices[0]
                # For a posteriori certification, l1(y) + eta is a second
                # upper bound on |f(w)|. The theoretical bound needs no sqrt.
                bound = min(lipschitz*diameter+3*eta, l1(values[0])+eta)
                return w, bound, panels, levels
    raise ValueError("no compatible image triangle")


def test():
    assert not contains_origin((c(1), c(2), c(3)))
    assert contains_origin((c(-2), c(-1), c(1)))
    assert contains_origin((c(1), c(0,1), c(-1,-1)))
    assert not contains_origin((c(1), c(1,1), c(2,1)))
    for m, delta, eta in ((1, c(Q(1,8),Q(1,16)), Q(1,2)),
                          (2, c(Q(1,32),Q(-1,64)), Q(1))):
        # Products of at most two complex factors on the convex polygon.
        # On the full square |w-delta| <= 3/2 for this double-zero test.
        L = Q(1) if m == 1 else Q(3)
        sample = lambda w, prec: pair_power(sub(w,delta), m)
        point, bound, k, j = witness(sample, L, ONE, m, Q(1,4), eta)
        actual = sample(point, Q(0))
        assert actual[0]**2+actual[1]**2 <= bound**2 and bound <= eta
        print(f"degree {m}: {4*k} boundary chords, depth {j}, certified |f| <= {bound}")
    try:
        witness(lambda w, e: ONE, 0, ONE, 1, Q(1,4), 1)
    except ValueError as exc:
        assert "winding" in str(exc)
    else:
        raise AssertionError("constant test accepted")
    print("PASS degenerate hull, shifted zeros, constant negative control")


if __name__ == "__main__":
    test()
