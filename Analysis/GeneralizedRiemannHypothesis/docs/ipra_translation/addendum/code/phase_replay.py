"""Exact good-fibre check of the two-generator phase construction, m=2.

The CM curve is y^2=x^3-35x-98 (discriminant of the CM order -7).
This checks rational-function evaluations over F_113. It does not select a
complex analytic branch, or serve as a proof of equality over a number field.
Uses only the Python standard library. Run with python3 phase_replay.py.
"""

P = 113
T, S, R = 7, 39, 67
V1, V2 = (28, 46), (49, 24)


def divide(a, b):
    return a * pow(b, -1, P) % P


def add(point, other):
    if point is None:
        return other
    if other is None:
        return point
    x, y = point
    u, v = other
    if x == u and (y + v) % P == 0:
        return None
    if point == other:
        slope = divide(3*x*x - 35, 2*y)
    else:
        slope = divide(v - y, u - x)
    new_x = (slope*slope - x - u) % P
    return (new_x, (slope*(x - new_x) - y) % P)


def half_polynomial(root, x):
    return ((x-root)**2 - 3*root**2 + 35) % P


def H(j, point):
    """Generators H1=P_r/P_t and H2=P_s/P_t. H3=y/P_t."""
    if point is None:
        return 0 if j == 3 else 1
    x, y = point
    denominator = half_polynomial(T, x)
    if denominator == 0:
        return None
    numerator = y if j == 3 else half_polynomial(R if j == 1 else S, x)
    return divide(numerator, denominator)


def main():
    points = [None] + [(x, y) for x in range(P) for y in range(P)
                       if (y*y - x**3 + 35*x + 98) % P == 0]
    assert add(V1, V1) == (S, 0) and add(V2, V2) == (R, 0)
    assert add((S, 0), (R, 0)) == (T, 0)
    assert set((T, S, R)) == {x for x in range(P)
                               if (x**3 - 35*x - 98) % P == 0}

    norm1, norm2, commutator, diagonal = [], [], [], []
    for point in points:
        shifted1, shifted2 = add(point, V1), add(point, V2)
        h1, h2, h3 = [H(j, point) for j in (1, 2, 3)]
        h11, h21 = H(1, shifted1), H(2, shifted1)
        h12, h22 = H(1, shifted2), H(2, shifted2)
        if None not in (h1, h11):
            norm1.append(h1*h11 % P)
        if None not in (h2, h22):
            norm2.append(h2*h22 % P)
        if None not in (h1, h21, h2, h12) and h2*h12:
            commutator.append(divide(h1*h21, h2*h12))
        if None not in (h1, h21, h3) and h3:
            diagonal.append(divide(h1*h21, h3))

    assert set(norm1) == {95} and set(norm2) == {11}
    assert set(commutator) == {98} and pow(98, 2, P) == P-1
    assert set(diagonal) == {1}
    assert [len(norm1), len(norm2), len(commutator), len(diagonal)] == [104, 104, 96, 100]
    c1 = [z for z in range(P) if z*z*norm1[0] % P == 1]
    c2 = [z for z in range(P) if z*z*norm2[0] % P == 1]
    assert len(c1)*len(c2) == 4
    assert 18**2 % P == commutator[0]
    c3 = {divide(a*b*diagonal[0], 18) for a in c1 for b in c2}
    assert c3 == {36, 77}
    print(f"Points: {len(points)}. Checked cyclic products: {len(norm1)}, {len(norm2)}.")
    print(f"Cyclic constants: {norm1[0]}, {norm2[0]}.")
    print(f"Order-four commutator: {commutator[0]} ({len(commutator)} evaluations).")
    print(f"Diagonal identity constant: {diagonal[0]} ({len(diagonal)} evaluations).")
    print(f"Coherent generator choices: {len(c1)*len(c2)}. Diagonal scalars: {sorted(c3)}.")


if __name__ == "__main__":
    main()
