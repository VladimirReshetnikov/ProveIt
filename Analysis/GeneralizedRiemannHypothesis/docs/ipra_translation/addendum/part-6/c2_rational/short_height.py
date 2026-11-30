"""Decide the strict rational short-height test. Pass one JSON file on the CLI."""
import argparse
from fractions import Fraction
from itertools import product
import json
from math import isqrt, lcm, prod


def rational(x):
    if type(x) not in (int, str, Fraction):
        raise ValueError("use integers or exact rational strings")
    return Fraction(x)


def square_matrix(rows, size):
    if len(rows) != size or any(len(row) != size for row in rows):
        raise ValueError("expected a square matrix of the ambient dimension")
    return [[rational(x) for x in row] for row in rows]


def inverse(matrix, positive=False):
    n = len(matrix)
    if positive and any(matrix[i][j] != matrix[j][i] for i in range(n) for j in range(i)):
        raise ValueError("Gram matrix must be symmetric")
    a = [row + [Fraction(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        if positive:
            # Without row swaps these pivots are the successive Schur complements.
            if a[j][j] <= 0:
                raise ValueError("Gram matrix must be positive definite")
        else:
            pivot = next((i for i in range(j, n) if a[i][j]), None)
            if pivot is None:
                raise ValueError("singular gauge")
            a[j], a[pivot] = a[pivot], a[j]
        pivot_value = a[j][j]
        a[j] = [x / pivot_value for x in a[j]]
        for i in range(n):
            if i != j:
                factor = a[i][j]
                a[i] = [x - factor*y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def ord_positive(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def dot(row, x):
    return sum(a*b for a, b in zip(row, x))


def parse_equations(raw, h):
    equations = []
    for terms in raw:
        poly = []
        for coeff, powers in terms:
            if len(powers) != h or any(type(a) is not int or a < 0 for a in powers):
                raise ValueError("invalid monomial exponents")
            coeff = rational(coeff)
            if coeff:
                poly.append((coeff, powers))
        if len({sum(powers) for _, powers in poly}) > 1:
            raise ValueError("cone equations must be homogeneous")
        equations.append(poly)
    return equations


def cone_contains(equations, z):
    return all(sum(c * prod(x**e for x, e in zip(z, powers))
                   for c, powers in poly) == 0 for poly in equations)


def decide(data):
    """Return a witness below the cap or certify the bounded scan found none."""
    h = len(data["gram"])
    if not h:
        raise ValueError("positive ambient dimension required")
    G = square_matrix(data["gram"], h)
    Gi = inverse(G, positive=True)
    W, T = rational(data["budget"]), rational(data["threshold"])
    if W < 1 or T <= 0:
        raise ValueError("require budget >= 1 and threshold > 0")
    equations = parse_equations(data.get("equations", []), h)
    D = 1
    gauges = []
    seen = set()
    for label, rows in data.get("gauges", {}).items():
        p = int(label)
        if p in seen or p < 2 or any(p % k == 0 for k in range(2, isqrt(p)+1)):
            raise ValueError("distinct prime gauge labels required")
        seen.add(p)
        A = square_matrix(rows, h)
        Ai = inverse(A)
        # Exact rational coefficients are in lowest terms.
        dp = max(ord_positive(a.denominator, p) for row in Ai for a in row)
        D *= p**dp
        gauges.append((p, A))

    congruences = []
    for p, A in gauges:
        for row in A:
            L = lcm(*(a.denominator for a in row))
            modulus = p**ord_positive(D*L, p)
            if modulus != 1:
                congruences.append(([int(a*L) for a in row], modulus))
    c = W.numerator // W.denominator
    # For X=z/D and Z=X/c, z' G z < (D*c)^2 T.
    cap = (D*c)**2 * T
    radii = []
    for i in range(h):
        bound = cap * Gi[i][i]
        radii.append(isqrt((bound.numerator-1) // bound.denominator))
    result = {"denominator": D, "multiplier": c, "integer_radii": radii,
              "strictly_below": False, "witness": None}
    for z in product(*(range(-r, r+1) for r in radii)):
        if not any(z) or any(dot(row, z) % m for row, m in congruences):
            continue
        q = sum(x * dot(row, z) for x, row in zip(z, G))
        if q < cap and cone_contains(equations, z):
            result.update(strictly_below=True,
                          witness=[str(Fraction(x, D*c)) for x in z],
                          squared_norm=str(q/(D*c)**2))
            break
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", help="JSON input file")
    with open(cli.parse_args().input, encoding="utf-8") as stream:
        print(json.dumps(decide(json.load(stream)), indent=2))
