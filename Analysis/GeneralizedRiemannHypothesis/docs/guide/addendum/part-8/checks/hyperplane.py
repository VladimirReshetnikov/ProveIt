"""Exact check of the distinguishing example in GL(2,F_3)."""
from itertools import product

q = 3
group = [
    (a, b, c, d)
    for a, b, c, d in product(range(q), repeat=4)
    if (a*d - b*c) % q
]
pointwise = [g for g in group if (g[0], g[2]) == (1, 0)]
setwise = [g for g in group if g[2] == 0]

def action_sum(subgroup):
    # Coefficients at e1 and -e1; all other coefficients vanish.
    coefficients = [0, 0]
    for a, b, c, d in subgroup:
        assert c == 0
        coefficients[a-1] += 1
        coefficients[(-a % q)-1] -= 1
    return tuple(coefficients)

assert len(group) == 48
assert len(pointwise) == 6 and len(setwise) == 12
assert action_sum(pointwise) == (6, -6)
assert action_sum(setwise) == (0, 0)
print("GL(2,F_3): order 48; pointwise subgroup 6 fixes v; setwise subgroup 12 averages v to zero.")
