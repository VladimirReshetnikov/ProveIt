#!/usr/bin/env python3
"""Exhaustive test over F_2. No dependencies outside the Python standard library.

Enumerate conjugacy orbits by elementary changes of basis. For one matrix in
each orbit compute Hall mu from its definition over every invariant subspace.
Compute type data independently from characteristic polynomials and kernels.
Weights are formal independent basis vectors, indexed by monic irreducibles.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import permutations
from math import prod


def apply(matrix, x):
    result = 0
    while x:
        bit = x & -x
        result ^= matrix[bit.bit_length() - 1]
        x ^= bit
    return result


def polynomial_product(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        b >>= 1
    return result


def polynomial_divmod(a, b):
    quotient = 0
    while a and a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        quotient ^= 1 << shift
        a ^= b << shift
    return quotient, a


@lru_cache(None)
def factors(poly):
    for divisor in range(2, poly):
        quotient, remainder = polynomial_divmod(poly, divisor)
        if remainder == 0:
            return factors(quotient) + factors(divisor)
    return (poly,) if poly != 1 else ()


def characteristic(matrix):
    n = len(matrix)
    result = 0
    for perm in permutations(range(n)):
        term = 1
        for j, i in enumerate(perm):
            entry = (matrix[j] >> i) & 1
            term = polynomial_product(term, entry ^ (2 if i == j else 0))
        result ^= term  # signs coincide in characteristic two
    return result


def kernel_dimension(matrix, poly):
    def evaluate(x):
        total = 0
        image = x
        coeffs = poly
        while coeffs:
            if coeffs & 1:
                total ^= image
            image = apply(matrix, image)
            coeffs >>= 1
        return total
    kernel_size = sum(evaluate(x) == 0 for x in range(1 << len(matrix)))
    assert kernel_size and kernel_size & (kernel_size - 1) == 0
    return kernel_size.bit_length() - 1


@lru_cache(None)
def spaces(n):
    """Each key is a subspace; the value lists its elements in basis coordinates."""
    coordinates = {frozenset({0}): (0,)}
    todo = deque(coordinates)
    while todo:
        subspace = todo.popleft()
        old = coordinates[subspace]
        for v in range(1, 1 << n):
            if v in subspace:
                continue
            ordered = old + tuple(x ^ v for x in old)
            larger = frozenset(ordered)
            if larger not in coordinates:
                coordinates[larger] = ordered
                todo.append(larger)
    return tuple(sorted(coordinates.items(), key=lambda pair: len(pair[0])))


def direct_hall(matrix):
    n = len(matrix)
    mu = {}
    green = Counter()
    for subspace, ordered in spaces(n):
        basis = [ordered[1 << j] for j in range(len(ordered).bit_length()-1)]
        images = [apply(matrix, v) for v in basis]
        if any(x not in subspace for x in images):
            continue
        restrict = tuple(ordered.index(x) for x in images)
        value = 1 if len(subspace) == 1 else -sum(a for t, a in mu.items() if t < subspace)
        mu[subspace] = value
        # beta_eta of a restriction is the sum of b_P with composition multiplicities.
        for p in factors(characteristic(restrict)):
            green[p] += value
    return mu[frozenset(range(1 << n))], {p: v for p, v in green.items() if v}


def predicted(matrix):
    ps = Counter(factors(characteristic(matrix)))
    mu = 1
    green = {}
    for p, mult in ps.items():
        deg = p.bit_length() - 1
        dim = kernel_dimension(matrix, p)
        assert dim % deg == 0
        h = dim // deg
        q = 1 << deg
        mu *= (-1)**h * q**(h*(h-1)//2) if h == mult else 0
        if len(ps) == 1:
            green[p] = -prod(1 - q**j for j in range(1, h))
    return mu, green


def encode(cols, n):
    return sum(c << (j*n) for j, c in enumerate(cols))


def decode(word, n):
    return tuple((word >> (j*n)) & ((1 << n)-1) for j in range(n))


def all_orbits(n):
    # All transvections e_j -> e_j+e_i generate GL(n,2).
    seen = bytearray(1 << (n*n))
    for word in range(len(seen)):
        if seen[word]:
            continue
        seen[word] = 1
        todo = [word]
        count = 0
        while todo:
            current = decode(todo.pop(), n)
            count += 1
            for j in range(n):
                for i in range(n):
                    if i == j:
                        continue
                    left = [v ^ (((v >> j) & 1) << i) for v in current]
                    left[j] ^= left[i]
                    next_word = encode(left, n)
                    if not seen[next_word]:
                        seen[next_word] = 1
                        todo.append(next_word)
        yield decode(word, n), count


def check_torus(n, class_records):
    """Test the torus pairing separately on the indicator of each GL-conjugacy class.

    Entries are independent formal weights b_P. For a semisimple primary class,
    the finite-field torus contains exactly deg(P) roots of P, each weighted by
    eta. Giving all those roots weight 1 makes b_P=deg(P).
    """
    if n == 0:
        return
    irr = next(f for f in range(1 << n, 1 << (n+1)) if f & 1 and factors(f) == (f,))
    group_size = prod(2**n-2**j for j in range(n))
    torus = Counter()
    for z in range(1, 1 << n):
        matrix = tuple(polynomial_divmod(polynomial_product(z, 1 << j), irr)[1] for j in range(n))
        key = (characteristic(matrix), tuple(kernel_dimension(matrix, p) for p in sorted(set(factors(characteristic(matrix))))))
        torus[key] += 1
    for matrix, orbit_size, mu, green in class_records:
        cp = characteristic(matrix)
        if not cp & 1:
            continue
        keys = tuple(sorted(set(factors(cp))))
        key = (cp, tuple(kernel_dimension(matrix, p) for p in keys))
        # Every torus class is semisimple primary, uniquely specified by this key.
        weighted = sum(v * (p.bit_length()-1) for p,v in green.items())
        assert orbit_size * mu * weighted * (2**n-1) == group_size * torus[key]


def check_degrees():
    # Count flags independently by recursively counting possible ordered bases.
    def basis_count(n, q):
        return prod(q**n-q**i for i in range(n))

    def compare(q, ds):
        n = sum(ds)
        unipotent_dimension = sum(x*y for i, x in enumerate(ds) for y in ds[i+1:])
        order = basis_count(n, q)
        parabolic = q**unipotent_dimension * prod(basis_count(d, q) for d in ds)
        assert order % parabolic == 0
        flags = order // parabolic
        degree = flags * prod(prod(q**i-1 for i in range(1,d)) for d in ds)
        assert degree * prod(q**d-1 for d in ds) == prod(q**i-1 for i in range(1,n+1))
        assert q**(n+1) * degree**2 >= (q-n) * order

    from itertools import combinations, combinations_with_replacement
    irr = [p for p in range(3, 1 << 6, 2) if factors(p) == (p,)]
    tests = 0
    for size in range(5):
        for group in combinations(irr, size):
            ds = tuple(p.bit_length()-1 for p in group)
            compare(2, ds)
            tests += 1
    # For q >= 5 there are at least four distinct nonzero-root linear labels,
    # and at least four irreducibles of each degree 2,...,5.
    extra = 0
    positive_bound = 0
    for q in (5,7,8,9,11,16,23):
        for size in range(5):
            for ds in combinations_with_replacement(range(1,6), size):
                compare(q, ds)
                positive_bound += (sum(ds) < q)
                extra += 1
    return tests, extra, positive_bound


if __name__ == '__main__':
    for n in range(5):
        matrices = types = 0
        class_records = []
        for representative, size in all_orbits(n):
            raw = direct_hall(representative)
            assert raw == predicted(representative), representative
            class_records.append((representative, size, *raw))
            matrices += size
            types += 1
        assert matrices == 2**(n*n)
        check_torus(n, class_records)
        print(f"F_2, dimension {n}: {types} similarity classes, {matrices} matrices; Hall formulas agree.")
    print("Torus pairing on every GL-conjugacy-class indicator in ranks 1 through 4: passed.")
    labels, extra, strict = check_degrees()
    print(f"Identity degrees and the lower bound: {labels} squarefree binary labels agree.")
    print(f"Seven additional field sizes: {extra} factor-degree profiles agree ({strict} with positive lower bound).")
