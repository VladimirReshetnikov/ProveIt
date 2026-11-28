"""Check Green's formulas from stable subspaces of every binary matrix through rank 4.

No external packages. Columns and polynomials over F_2 use low-bit-first encoding.
Store C_eta as a vector of coefficients of the independent sums s_P.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import prod

IRRED = (2, 3, 7, 11, 13, 19, 25, 31)
MAX_RANK = 4


def degree(p):
    return p.bit_length() - 1


def mul(p, q):
    result = 0
    while q:
        if q & 1:
            result ^= p
        p <<= 1
        q >>= 1
    return result


def rem(p, q):
    while degree(p) >= degree(q):
        p ^= q << (degree(p) - degree(q))
    return p


def quo(p, q):
    result = 0
    while degree(p) >= degree(q):
        shift = degree(p) - degree(q)
        result |= 1 << shift
        p ^= q << shift
    assert p == 0
    return result


@cache
def factors(p):
    powers = []
    for f in IRRED:
        a = 0
        while not rem(p, f):
            a += 1
            p = quo(p, f)
        powers.append(a)
    assert p == 1
    return tuple(powers)


def columns(n):
    return product(range(1 << n), repeat=n)


def linear_table(cols):
    out = [0]
    for c in cols:
        out += [x ^ c for x in out]
    return tuple(out)


def characteristic(cols):
    n = len(cols)
    det = 0
    for perm in permutations(range(n)):
        term = 1
        for j, i in enumerate(perm):
            term = mul(term, (2 if i == j else 0) ^ ((cols[j] >> i) & 1))
            if not term:
                break
        det ^= term
    return det


def subspaces(n):
    """One ordered basis and coordinate dictionary per subspace."""
    current = {frozenset({0}): ()}
    for dim in range(n):
        for members, basis in list(current.items()):
            if len(basis) == dim:
                for x in range(1 << n):
                    if x not in members:
                        larger = members.union(x ^ y for y in members)
                        current.setdefault(larger, basis + (x,))
    return [(b, {v: i for i, v in enumerate(linear_table(b))}) for b in current.values()]


def p_of_g(p, tab, v):
    acc = 0
    while p:
        if p & 1:
            acc ^= v
        v = tab[v]
        p >>= 1
    return acc


def independent_value(cols, tab, sub, data, exps):
    """Use the Hall inverse recursion and the defining convolution."""
    green = [0] * len(IRRED)
    mark = 0
    mu = 1 if not cols else 0
    for basis, coords in sub:
        if len(basis) == len(cols):
            continue
        images = [tab[v] for v in basis]
        if any(v not in coords for v in images):
            continue
        small = tuple(coords[v] for v in images)
        weight, _, _, mults = data[small]
        mu -= weight
        mark += weight * prod((i + 2) ** a for i, a in enumerate(mults))
        for i, a in enumerate(mults):
            green[i] += a * weight
    mark += mu * prod((i + 2) ** a for i, a in enumerate(exps))
    return mu, tuple(y + mu * a for y, a in zip(green, exps)), mark


def verify_values():
    data = {}
    for n in range(MAX_RANK + 1):
        sub = subspaces(n)
        for cols in columns(n):
            tab = linear_table(cols)
            exps = factors(characteristic(cols))
            mu, green, mark = independent_value(cols, tab, sub, data, exps)
            socle = []
            for i, a in enumerate(exps):
                if a:
                    p = IRRED[i]
                    null_size = sum(p_of_g(p, tab, v) == 0 for v in range(1 << n))
                    r, rest = divmod(degree(null_size), degree(p))
                    assert not rest
                    socle.append((i, 1 << degree(p), r))
            expected_mu = prod((-1)**r * q**(r*(r-1)//2) for i, q, r in socle)
            if any(r != exps[i] for i, _, r in socle):
                expected_mu = 0
            assert mu == expected_mu
            expected = [0] * len(IRRED)
            if len(socle) == 1:
                i, q, r = socle[0]
                expected[i] = -prod(1 - q**j for j in range(1, r))
            assert green == tuple(expected)
            assert mark == prod(1 - q**j * (i+2) for i, q, r in socle for j in range(r))
            data[cols] = mu, green, mark, exps
        print(f"rank {n}: {2**(n*n):,} matrices; {len(sub)} candidate subspaces per matrix")
    return data


def verify_blocks(data):
    pairs = lifts = 0
    for a in range(MAX_RANK+1):
        for b in range(MAX_RANK+1-a):
            for A in columns(a):
                for B in columns(b):
                    mass = sum_mark = semisimple_weight = 0
                    coefficients = [0] * len(IRRED)
                    for X in product(range(1 << a), repeat=b):
                        block = A + tuple((col << a) ^ x for col, x in zip(B, X))
                        mu, green, mark, _ = data[block]
                        mass += 1
                        sum_mark += mark
                        semisimple_weight += mu
                        for i, c in enumerate(green):
                            coefficients[i] += c
                    assert semisimple_weight == mass * data[A][0] * data[B][0]
                    assert sum_mark == mass * data[A][2] * data[B][2]
                    if a and b:
                        assert coefficients == [0] * len(IRRED)
                    pairs += 1
                    lifts += mass
    print(f"block tests: {pairs:,} ordered diagonal-block pairs, {lifts:,} extensions, including zero blocks")


def verify_torus(data):
    """Compare weighted GL class counts and field elements, by minimal polynomial.
    Choose one representative root per Frobenius orbit as the test function eta.
    This tests coefficient 1, not the degree of the orbit, in each root sum.
    """
    for n, modulus in enumerate((0, 3, 7, 11, 19)):
        if n == 0:
            continue
        total = prod(2**n - 2**j for j in range(n))
        weights = Counter()
        for cols in columns(n):
            mu, green, _, exps = data[cols]
            if exps[0] == 0:
                for j, value in enumerate(green):
                    if value:
                        weights[j] += mu * value
        orbit_counts = Counter()
        seen = set()
        for x in range(1, 1 << n):
            if x in seen:
                continue
            orbit = []
            y = x
            while y not in seen:
                seen.add(y)
                orbit.append(y)
                y = rem(mul(y, y), modulus)
            field_value = lambda coeff: rem(coeff, modulus)
            for i, polynomial in enumerate(IRRED):
                h = 0
                for bit in reversed(range(degree(polynomial)+1)):
                    h = field_value(mul(h, x)) ^ ((polynomial >> bit) & 1)
                if h == 0:
                    assert degree(polynomial) == len(orbit)
                    orbit_counts[i] += 1
                    break
            else:
                raise ValueError("Missing minimal polynomial")
        for j in range(len(IRRED)):
            assert weights[j] * (2**n - 1) == total * orbit_counts[j]
        print(f"torus rank {n}: all {total:,} invertible matrices versus {2**n-1} nonzero field elements")


if __name__ == "__main__":
    records = verify_values()
    verify_blocks(records)
    verify_torus(records)
