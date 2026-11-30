"""Check the finite mirror identities and the need for pairwise prime tests."""

from itertools import combinations, product

MODULUS = 25
ZETA = 2
ZETA_INVERSE = pow(ZETA, -1, MODULUS)


def add(x, y):
    return tuple((a + b) % MODULUS for a, b in zip(x, y, strict=True))


def scalar_phase(x):
    factors = (ZETA, ZETA_INVERSE, ZETA, ZETA_INVERSE)
    return tuple((a * b) % MODULUS for a, b in zip(x, factors, strict=True))


def mirror(t, u, v):
    # z(h) = h[0], y(h) = h[1], and c switches coordinates 0<->3, 1<->2.
    return (t * (u[0] * v[1] - u[2] * v[3])) % MODULUS


def prime_tests(generators):
    yield from generators
    for x, y in combinations(generators, 2):
        yield add(x, y)


def main():
    generators = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    points = list(prime_tests(generators))
    assert len(points) == 10
    assert all(mirror(1, g, g) == 0 for g in generators)
    failed = [(n, mirror(1, x, x)) for n, x in enumerate(points) if mirror(1, x, x)]
    assert failed == [(4, 1), (9, 24)]
    for u, v in product(points, repeat=2):
        for t in range(MODULUS):
            uv = add(u, v)
            assert (mirror(t, uv, uv) - mirror(t, u, u) - mirror(t, v, v)) % MODULUS == (
                mirror(t, u, v) + mirror(t, v, u)
            ) % MODULUS
            assert mirror(t * ZETA, scalar_phase(u), v) == mirror(t * ZETA**2, u, v)
            assert mirror(t * ZETA, v, scalar_phase(u)) == mirror(t, v, u)
    # The source's unit condition makes every coefficient available
    # in the phase subtraction even over a non-field coefficient ring.
    assert {(ZETA**2 - 1) * t % MODULUS for t in range(MODULUS)} == set(range(MODULUS))
    print('Z/25, four generators, ten tests: four singleton tests passed;')
    print('pair (1,2) has diagonal 1 and pair (3,4) has diagonal 24.')
    print('2500 scalar and ordered-pair checks passed for polarization and both phase identities.')


if __name__ == '__main__':
    main()
