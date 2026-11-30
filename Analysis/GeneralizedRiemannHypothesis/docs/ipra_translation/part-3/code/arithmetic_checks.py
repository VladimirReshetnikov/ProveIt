"""Exact checks of the quadratic norm construction and trace-dual algorithm."""

from collections import deque
from fractions import Fraction
from itertools import count
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def quadratic_norm(element, c):
    a, b = element
    return a * a + a * b + c * b * b


def product_conjugate(left, right, c):
    a, b = left
    u, v = right
    return a * (u + v) + c * b * v, b * u - a * v


def residue_collision(p, root):
    """Return a nonzero u,v of size at most floor(sqrt(p)), u+v*root=0."""
    seen = {}
    bound = isqrt(p)
    for a in range(bound + 1):
        for b in range(bound + 1):
            residue = (a + b * root) % p
            if residue in seen:
                u, v = seen[residue]
                return a - u, b - v
            seen[residue] = a, b
    raise AssertionError("square-box pigeonhole")


def norm_checks(d, wanted):
    c = (d + 1) // 4
    colors = {}
    checked = 0
    pairs = 0
    nontrivial = None
    for k in count(1):
        p = 1 + k * d
        if not prime(p) or p == 2:
            continue
        root = next(s for s in range(p) if (s*s - s + c) % p == 0)
        a, b = residue_collision(p, root)
        norm = quadratic_norm((a, b), c)
        assert norm > 0 and norm % p == 0
        h = norm // p
        assert 1 <= h <= c + 2
        key = h, a % h, b % h
        if key in colors:
            previous, previous_element = colors[key]
            u, v = product_conjugate((a, b), previous_element, c)
            assert u % h == 0 and v % h == 0
            result = u // h, v // h
            assert quadratic_norm(result, c) == previous * p
            pairs += 1
            if h > 1 and nontrivial is None:
                nontrivial = (previous, p, h, result)
        else:
            colors[key] = p, (a, b)
        checked += 1
        if checked == wanted:
            break
    assert pairs > 0
    return pairs, nontrivial


def gaussian_checks():
    count_checked = 0
    for p in range(5, 4000, 4):
        if prime(p):
            s = next(z for z in range(p) if (z*z + 1) % p == 0)
            a, b = residue_collision(p, s)
            assert a*a + b*b == p
            count_checked += 1
    return count_checked


def quartic_mul(left, right):
    """Coordinates on 1,i,w,iw with i^2=-1 and w^2=w-1."""
    out = [0]*4
    for j, a in enumerate(left):
        for k, b in enumerate(right):
            i_power = (j % 2) + (k % 2)
            w_power = j // 2 + k // 2
            coefficient = a*b*(-1 if i_power == 2 else 1)
            idx = i_power % 2
            if w_power == 2:
                out[idx] -= coefficient
                out[2 + idx] += coefficient
            else:
                out[idx + 2*w_power] += coefficient
    return out


def quartic_trace(value):
    return 4*value[0] + 2*value[2]


def inverse(matrix):
    n = len(matrix)
    rows = [list(map(Fraction, row)) + [Fraction(int(i == j)) for j in range(n)]
            for i, row in enumerate(matrix)]
    for i in range(n):
        pivot = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        scale = rows[i][i]
        rows[i] = [x/scale for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i:
                scale = row[i]
                rows[j] = [x - scale*y for x, y in zip(row, rows[i])]
    return [row[n:] for row in rows]


def is_integral_quartic(numerators, denominator):
    value = numerators
    traces = []
    coefficients = [1]
    for degree in range(1, 5):
        traces.append(quartic_trace(value))
        total = sum(coefficients[degree-i] * traces[i-1]
                    for i in range(1, degree + 1))
        assert total % degree == 0
        coeff = -total // degree
        if coeff % (denominator ** degree):
            return False
        coefficients.append(coeff)
        value = quartic_mul(value, numerators)
    return True


def trace_dual_check(scales):
    basis = [tuple(s * int(i == j) for j in range(4))
             for i, s in enumerate(scales)]
    trace_matrix = [[quartic_trace(quartic_mul(x, y)) for y in basis] for x in basis]
    # disc(Z[i,w])=144 follows from the tensor trace matrix.
    order_discriminant = 144 * prod(scales)**2
    inv = inverse(trace_matrix)
    generators = []
    for j in range(4):
        col = [inv[i][j] * order_discriminant for i in range(4)]
        assert all(x.denominator == 1 for x in col)
        generators.append(tuple(map(int, col)))
    # Traverse just the trace dual modulo the order.
    zero = (0, 0, 0, 0)
    queue = deque([zero])
    seen = {zero}
    index = 0
    while queue:
        item = queue.popleft()
        multipliers = [x*s for x, s in zip(item, scales)]
        index += is_integral_quartic(multipliers, order_discriminant)
        for col in generators:
            new = tuple((a + b) % order_discriminant for a, b in zip(item, col))
            if new not in seen:
                seen.add(new)
                queue.append(new)
    assert len(seen) == order_discriminant
    assert index == prod(scales)
    return order_discriminant, index, order_discriminant // index**2


def main():
    for d in (7, 23, 31, 47, 79):
        pairs, example = norm_checks(d, 40)
        print(f"d={d}: 40 split primes, {pairs} repeated colors, h>1 example {example}")
    print(f"Gaussian norm verified at {gaussian_checks()} primes")
    for basis in ((1, 1, 1, 1), (1, 2, 1, 2)):
        D, I, final = trace_dual_check(basis)
        print(f"quartic basis scales {basis}: order discriminant {D}, index {I}, field discriminant {final}")


if __name__ == "__main__":
    main()
