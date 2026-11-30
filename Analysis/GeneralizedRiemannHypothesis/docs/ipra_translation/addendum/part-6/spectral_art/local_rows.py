"""Finite checks for the split inertia–Frobenius relation test, using Z/p^j.

All integer operations and enumeration bounds are explicit. This checks finite
presentations and does not compute a global Galois representation.
"""
from itertools import product


def saturated_image(matrix, p, j, depth):
    """Solve M b = p^depth v (mod p^(j+depth)) for every output v."""
    low = p**j
    scale = p**depth
    high = scale * low
    cols = len(matrix[0]) if matrix else 0
    out = set()
    for b in product(range(high), repeat=cols):
        scaled = tuple(sum(x * y for x, y in zip(row, b)) % high for row in matrix)
        if all(t % scale == 0 for t in scaled):
            out.add(tuple(t // scale for t in scaled))
    return out


def mixed_quadratic(j):
    """G_Q2 quotient C2 x C_(2^j), with chi(i)=-1 and chi(F)=1."""
    modulus = 2**j
    # Matrix on the complementary column: the two inertia coordinates
    # followed by the first (quotient-by-invariants) Frobenius coordinate.
    sat = saturated_image([[-2], [0], [0]], 2, j, 1)
    assert sat == {(s, 0, 0) for s in range(modulus)}
    passed = []
    cocycles = []
    for x, y, a, b in product(range(modulus), repeat=4):
        # x,y are the inertia values and a,b the Frobenius values.
        # The two group relations are inertia^2=1 and inertia*F=F*inertia.
        if 2*y % modulus == 0 and 2*a % modulus == 0:
            cocycles.append((x, y, a, b))
            if (x, y, a) in sat:
                passed.append((x, y, a, b))
    assert set(passed) == {(x, 0, 0, b) for x in range(modulus) for b in range(modulus)}
    assert len(cocycles) == 4 * len(passed)
    return len(cocycles), len(passed)


def sharp_depth():
    cases = 0
    for p, j, s in product((2, 3), (1, 2, 3), (1, 2, 3)):
        v = p**(s+j-1)
        first = [[p**s], [0]]
        second = [[p**s], [v]]
        assert all((a[0] - b[0]) % v == 0 for a, b in zip(first, second))
        left = saturated_image(first, p, j, s)
        right = saturated_image(second, p, j, s)
        assert (1, 0) in left and (1, 0) not in right
        assert right == {(k, (p**(j-1)*k) % (p**j)) for k in range(p**j)}
        cases += 1
    return cases


def diagonal_cases():
    cases = 0
    for p, j, s in product((2, 3), (1, 2), (0, 1, 2)):
        q = p**j
        for a, b in product(range(s + 1), repeat=2):
            # Left unimodular shear of a matrix with pivots p^a,p^b.
            rows = [[p**a, 0], [p**a, p**b], [2*p**a, -p**b]]
            expected = {(x, y, (3*x - y) % q) for x in range(q) for y in range(q)}
            assert saturated_image(rows, p, j, s) == expected
            cases += 1
    return cases


def binary_product(x, y, irreducible):
    result = 0
    order = 1 << (irreducible.bit_length() - 1)
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x & order:
            x ^= irreducible
    return result


def frobenius_cases():
    # The degree-4 and degree-6 irreducibles are x^4+x+1 and x^6+x+1.
    # Check the finite-field property, then enumerate A*sigma - Id directly.
    checked = 0
    for polynomial, coefficient_degree, d, f in [(0b10011, 2, 2, 1), (0b1000011, 1, 3, 1)]:
        order = 1 << (polynomial.bit_length() - 1)
        def mul(a, b):
            return binary_product(a, b, polynomial)
        def frob(a, power):
            for _ in range(power):
                a = mul(a, a)
            return a
        for a in range(1, order):
            assert any(mul(a, b) == 1 for b in range(1, order))
        scalars = [a for a in range(order) if frob(a, coefficient_degree) == a]
        assert len(scalars) == 2**coefficient_degree
        matrix = ((1, 1), (0, 1)) if d == 2 else ((0, 1), (1, 1))
        values = set()
        for x, y in product(range(order), repeat=2):
            a, b = frob(x, f), frob(y, f)
            c, e = (mul(row[0], a) ^ mul(row[1], b) for row in matrix)
            values.add((c ^ x, e ^ y))
        for value in product(scalars, repeat=2):
            assert value in values
            checked += 1
    normal = 0
    for p, j in product((2, 3, 5), range(1, 5)):
        modulus = p**j
        for m in range(1, 2 * modulus + 1):
            # The cyclic difference is measured in a trace-one normal basis.
            success = all((-(i-1 if i else m-1) + i) % modulus == 1
                          for i in range(m))
            assert success == (m % modulus == 0)
            normal += 1
    return checked, normal


if __name__ == "__main__":
    for j in (1, 2, 3, 4):
        ambient, allowed = mixed_quadratic(j)
        print(f"Q_2 sign plus trivial, j={j}: {ambient} cocycles, {allowed} pass")
    print("sharp precision comparisons:", sharp_depth())
    print("two-pivot sheared presentations:", diagonal_cases())
    print("Frobenius targets, trace-one normal-basis cases:", *frobenius_cases())
