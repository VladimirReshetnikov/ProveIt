"""Check the full flat monic-word scan over small prime fields.

The packet masks search for canonical monic quotient words. Separate arithmetic
verifies the cumulative product U and residual V with F=UV. A newly accepted
factor H is removed once, even when its multiplicity in F is greater than one.
Python 3, standard library only. Run beside orbits.py.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from orbits import add, divide, monic, packet_divides, prime, product_poly, require, trim


ONE = (1,)


def remainder(a, h, p):
    return divide(a, h, p)[1]


def negative(a, p):
    return trim((-c) % p for c in a)


@lru_cache(None)
def literal_irreducible(p, h):
    degree = len(h) - 1
    return all(not packet_divides(p, monic(p, e, b), h)
               for e in range(1, degree) for b in range(p**e))


@lru_cache(None)
def bezout_row(p, earlier, h):
    """Supply A with degree below deg(H) and B such that A*earlier+B*H=1."""
    e = len(h) - 1
    for word in product(range(p), repeat=e):
        a = trim(word)
        mul_a = product_poly(a, earlier, p)
        if remainder(mul_a, h, p) == ONE:
            b, residual = divide(add(ONE, negative(mul_a, p), p), h, p)
            require(not residual, 'invalid Bezout supplier')
            return a, b
    raise ArithmeticError('the two distinct accepted monics have no Bezout row')


def verify_step(p, f, h, accepted, u, v, rows):
    require(len(rows) == len(accepted), 'missing inverse for an earlier label')
    inverse = ONE
    for earlier, (a, b) in zip(accepted, rows):
        require(len(a) < len(h), 'inverse word outside residue space')
        bezout = add(product_poly(a, earlier, p), product_poly(b, h, p), p)
        require(bezout == ONE, 'invalid local Bezout identity')
        inverse = remainder(product_poly(inverse, a, p), h, p)
    require(remainder(product_poly(inverse, u, p), h, p) == ONE, 'product is not a unit')
    require(remainder(f, h, p) == (), 'accepted label does not divide the input')
    residue_v = remainder(v, h, p)
    readback = remainder(product_poly(inverse, remainder(product_poly(u, v, p), h, p), p), h, p)
    require(readback == () and readback == residue_v, 'inverse did not transfer a zero to V')
    quotient, residual = divide(v, h, p)
    require(not residual and quotient[-1] == 1, 'residual quotient is not monic')
    return product_poly(u, h, p), quotient


def replay(p, f, stats):
    require(prime(p) and f and f[-1] == 1, 'expected a monic over a prime field')
    degree = len(f) - 1
    u, v = ONE, f
    sum_degrees = 0
    accepted = []
    for e in range(1, degree+1):
        for code in range(p**e):
            h = monic(p, e, code)
            stats['flat positions'] += 1
            if packet_divides(p, h, f) and literal_irreducible(p, h):
                rows = [bezout_row(p, earlier, h) for earlier in accepted]
                u, v = verify_step(p, f, h, accepted, u, v, rows)
                accepted.append(h)
                sum_degrees += e
                stats['accepted updates'] += 1
                stats['local Bezout identities'] += len(rows)
            # Includes rejected positions and verifies every prefix, not just the last.
            require(product_poly(u, v, p) == f, 'prefix factorization')
            require(sum_degrees == len(u)-1 and sum_degrees + len(v)-1 == degree,
                    'prefix degree invariant')
    require(sum_degrees <= degree, 'final saturated degree budget')
    return accepted, v, sum_degrees


def main():
    stats = Counter()
    for p, max_degree in [(2, 6), (3, 4)]:
        count = 0
        for degree in range(max_degree+1):
            for code in range(p**degree):
                replay(p, monic(p, degree, code), stats)
                count += 1
        print(f'p={p}: {count} monic inputs, every degree 0 through {max_degree}')
    for p, m, expected in [(2, 6, 3), (2, 8, 1), (3, 6, 2)]:
        f = (p-1,) + (0,)*(m-1) + (1,)
        labels, residual, degree = replay(p, f, stats)
        require(degree == expected and len(residual) == m - degree + 1,
                'incorrect repeated-factor budget')
        print(f'T^{m}-1 mod {p}: {len(labels)} accepted labels, '
              f'degree sum {degree}, residual degree {len(residual)-1}')
    for key in ['flat positions', 'accepted updates', 'local Bezout identities']:
        print(f'{key}: {stats[key]}')
    print('all complete prefix checks passed')


if __name__ == '__main__':
    main()
