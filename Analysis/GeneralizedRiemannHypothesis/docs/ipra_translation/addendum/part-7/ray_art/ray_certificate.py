"""Exact ray certificates in the real quadratic ring Z[sqrt(s)], s = 2,3 mod 4.

A principal ideal a*O imposes the zero-cost local condition. In a scalar
extension all conjugates of the candidate are tested. A totally positive
weight H determines the squared archimedean form. All computations use
integers and pairs of rational numbers, including the strict cap comparison.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt
import json


@dataclass(frozen=True)
class Quadratic:
    s: int
    x: Fraction
    y: Fraction = Fraction(0)

    def __post_init__(self):
        object.__setattr__(self, "x", Fraction(self.x))
        object.__setattr__(self, "y", Fraction(self.y))

    def __mul__(self, other):
        if self.s != other.s:
            raise ValueError("field mismatch")
        return Quadratic(self.s, self.x*other.x + self.s*self.y*other.y,
                         self.x*other.y + self.y*other.x)

    def power(self, n):
        if n < 0:
            raise ValueError("nonnegative power required")
        value = Quadratic(self.s, 1)
        factor = self
        while n:
            if n & 1:
                value = value * factor
            n //= 2
            factor = factor * factor
        return value

    def norm(self):
        return self.x**2 - self.s*self.y**2

    def scaled(self, c):
        return Quadratic(self.s, c*self.x, c*self.y)

    def all_absolute_values_below(self, threshold):
        # max(|x+y sqrt(s)|, |x-y sqrt(s)|) = |x|+|y|sqrt(s).
        margin = threshold - abs(self.x)
        return margin > 0 and self.s*self.y**2 < margin**2

    def pair(self):
        return [str(self.x), str(self.y)]


def bilinear(gram, a, b):
    g, h, j = gram
    return g*a[0]*b[0] + h*(a[0]*b[1]+a[1]*b[0]) + j*a[1]*b[1]


def reduce_binary(gram):
    """Gauss-reduce an integral positive definite two-dimensional form."""
    g, h, j = gram
    if any(x.denominator != 1 for x in gram) or g <= 0 or g*j <= h*h:
        raise ValueError("a positive definite integral form is required")
    u, v = (1, 0), (0, 1)
    # On every swap, the positive integral norm of u strictly decreases.
    for _ in range(int(g)+1):
        square = bilinear(gram, u, u)
        k = (2*bilinear(gram, u, v)+square) // (2*square)
        v = (v[0]-k*u[0], v[1]-k*u[1])
        if bilinear(gram, v, v) >= square:
            cross = bilinear(gram, u, v)
            assert 2*abs(cross) <= square
            assert abs(u[0]*v[1]-v[0]*u[1]) == 1
            assert 3*square*square <= 4*(g*j-h*h)
            return u
        u, v = v, u
    raise ArithmeticError("Gauss reduction exceeded its decreasing norm bound")


def certificate(a, weight, budget, m, cap):
    if (a.s < 2 or a.s % 4 not in (2, 3)
            or any(a.s % (p*p) == 0 for p in range(2, isqrt(a.s)+1))):
        raise ValueError("s must be squarefree, positive and 2 or 3 mod 4")
    budget, cap = Fraction(budget), Fraction(cap)
    if (a.s != weight.s or a.norm() == 0 or weight.x <= 0 or weight.norm() <= 0
            or budget < 1 or m < 1 or cap <= 0):
        raise ValueError("invalid ideal, weights, root degree, budget or cap")
    if any(z.denominator != 1 for z in (a.x, a.y, weight.x, weight.y)):
        raise ValueError("this replay takes integral ideal generators and weights")
    # Gram of the two basis elements a^m and a^m sqrt(s), in the weighted trace.
    trace_weight = (weight * a * a).power(m)
    s = a.s
    gram = (2*trace_weight.x, 2*s*trace_weight.y, 2*s*trace_weight.x)
    square_disc = 4*s * a.norm()**(2*m) * weight.norm()**m
    assert gram[0]*gram[2]-gram[1]**2 == square_disc
    z = reduce_binary(gram)
    alpha = a.power(m) * Quadratic(s, *z)
    power_budget = budget**m
    denominator = power_budget.numerator // power_budget.denominator
    radicand = alpha.scaled(Fraction(1, denominator))
    # All archimedean squared heights to power m are the conjugates of this.
    square_heights = weight.power(m) * radicand * radicand
    assert square_heights.x > 0 and square_heights.norm() > 0
    assert square_heights.norm() >= (a.norm()**2 * weight.norm())**m / denominator**4
    assert 1 <= denominator <= budget**m
    return {
        "root_degree_over_base_at_most": m, "denominator_charge_to_power_m": denominator,
        "integer_coordinates_in_ideal_power": list(z), "radicand": radicand.pair(),
        "rational_polynomial_for_root": {
            str(2*m): "1", str(m): str(-2*radicand.x), "0": str(radicand.norm())
        },
        "strictly_below_cap": square_heights.all_absolute_values_below(cap**m),
        "squared_price": str(a.norm()**2*weight.norm()/budget**4)
    }


def replay():
    a, h = Quadratic(2, 3, 1), Quadratic(2, 1)
    examples = []
    for m in (1, 2, 3, 4, 8, 16):
        row = certificate(a, h, 1, m, 9)
        assert row["strictly_below_cap"] == (m != 1)
        assert not certificate(a, h, 1, m, 7)["strictly_below_cap"]
        examples.append({"case": "split ideal above 7", **row})
    row2 = examples[1]
    assert row2["rational_polynomial_for_root"] in (
        {"4":"1","2":"-2","0":"-49"}, {"4":"1","2":"2","0":"-49"})
    for m in (2, 5, 11, 18):
        row = certificate(a, h, Fraction(5, 2), m, Fraction(13, 10))
        assert row["squared_price"] == str(Fraction(28,25)**2)
        if m >= 11:
            assert row["strictly_below_cap"]
        examples.append({"case": "nonintegral budget", **row})
    for s, gen, w in [(3, (2,1), (2,1)), (6, (5,1), (3,1)), (14, (2,1), (4,1))]:
        for m in (1, 3, 7):
            row = certificate(Quadratic(s,*gen), Quadratic(s,*w), 2, m, 150)
            assert row["strictly_below_cap"]
            examples.append({"case": f"weighted form s={s}", **row})
    print(json.dumps(examples, indent=2))


if __name__ == "__main__":
    replay()
