#!/usr/bin/env python3
"""Finite checks for inert shell counting. Python 3, standard library only.

The ring at precision e is (Z/2^e)[w]/(w^2+w+1).
Encoding a+b*w as a + 2^e*b keeps carries in characteristic 2^e.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import product
from math import prod


class Ring:
    def __init__(self, precision):
        self.e = precision
        self.mod = 2**precision
        self.size = self.mod**2
        self.omega = self.mod

    def pack(self, a, b=0):
        return a % self.mod + self.mod * (b % self.mod)

    def coeffs(self, x):
        return x % self.mod, x // self.mod

    def add(self, x, y):
        a, b = self.coeffs(x)
        c, d = self.coeffs(y)
        return self.pack(a+c, b+d)

    def mul(self, x, y):
        a, b = self.coeffs(x)
        c, d = self.coeffs(y)
        return self.pack(a*c-b*d, a*d+b*c-b*d)

    def star(self, x):
        a, b = self.coeffs(x)
        return self.pack(a-b, -b)

    def scale(self, k, x):
        a, b = self.coeffs(x)
        return self.pack(k*a, k*b)


def submodules(ring, n):
    """Enumerate all submodules by adjoining cyclic modules. Retain generators."""
    vectors = list(product(range(ring.size), repeat=n))
    index = {v: j for j, v in enumerate(vectors)}
    plus = [[index[tuple(ring.add(a, b) for a, b in zip(v, w))] for w in vectors]
            for v in vectors]
    cyclic = [frozenset(index[tuple(ring.mul(c, a) for a in v)]
                        for c in range(ring.size)) for v in vectors]
    zero = frozenset([0])
    seen = {zero}
    pending = deque([(zero, ())])
    while pending:
        space, generators = pending.popleft()
        yield vectors, space, generators
        # Adjoining translates of the same cyclic module gives the same span.
        left = set(range(len(vectors))) - space
        while left:
            i = min(left)
            span = frozenset(plus[u][w] for u in space for w in cyclic[i])
            # Deduplicate inputs modulo space and unit scaling only. Points in
            # a proper submodule of span can still generate a smaller extension.
            associates = {plus[u][w] for u in space for w in cyclic[i]
                          if cyclic[w] == cyclic[i]}
            left.difference_update(associates)
            if span not in seen:
                seen.add(span)
                pending.append((span, generators+(i,)))


def log_base_four(power):
    e = 0
    while power > 1 and power % 4 == 0:
        e += 1
        power //= 4
    assert power == 1
    return e


def quotient_conjugate_partition(ring, n, vectors, sub):
    """Compute r_j from the cardinalities of the successive images 2^j D."""
    sizes = []
    for j in range(ring.e + 1):
        div = 2**j
        inter = sum(all(a % div == b % div == 0 for a, b in
                        (ring.coeffs(x) for x in vectors[i])) for i in sub)
        sizes.append(4**((ring.e-j)*n) // inter)
    return tuple(r for a, b in zip(sizes, sizes[1:]) if (r := log_base_four(a//b)))


def type_count(n, ranks, q=4):
    if not ranks:
        return 1
    a, h = sum(ranks), sum(r*r for r in ranks)
    numerator = prod(1-Fraction(1, q**(n-i)) for i in range(ranks[0]))
    denominator = prod(1-Fraction(1, q**s) for r, rnext in
                       zip(ranks, (*ranks[1:], 0)) for s in range(1, r-rnext+1))
    return q**(n*a-h)*numerator/denominator


def check_quotients(n, e):
    ring = Ring(e)
    counted = Counter(quotient_conjugate_partition(ring, n, vectors, sub)
                      for vectors, sub, _ in submodules(ring, n))
    all_ranks = {tuple(sorted((x for x in pair if x), reverse=True))
                 for pair in product(range(n+1), repeat=e)}
    assert counted.keys() == all_ranks
    for ranks, count in counted.items():
        assert count == type_count(n, ranks), (ranks, count)
    print(f"Index types n={n}, e={e}: {sum(counted.values())} submodules, "
          f"{len(counted)} types; counts by r_j {sorted(counted.items())}")


def check_graphs(partition):
    """Enumerate *all* pairing matrices and impose the full Hermitian equation.

    Pairings in (1/2^e)O/O use a shared denominator 2^e. Entry (i,j) is
    divisible by 2^(e-min(lambda_i,lambda_j)) in the numerator. The adjacent
    two equations include the skew equation and a shifted complement torsor.
    """
    e, n = max(partition), len(partition)
    ring = Ring(e)
    allowed = []
    shift = []
    for i, ei in enumerate(partition):
        for j, ej in enumerate(partition):
            multiplier = 2**(e-min(ei, ej))
            allowed.append(sorted({ring.scale(multiplier, x) for x in range(ring.size)}))
            entry = 1 if i == j else (ring.omega if i < j else ring.star(ring.omega))
            shift.append(ring.scale(multiplier, entry))
    total = skew = shifted = 0
    for matrix in product(*allowed):
        total += 1
        norm = [ring.add(matrix[i*n+j], ring.star(matrix[j*n+i]))
                for i in range(n) for j in range(i, n)]
        skew += not any(norm)
        shifted += all(ring.add(v, shift[i*n+j]) == 0
                       for (i, j), v in zip(((i, j) for i in range(n)
                                            for j in range(i, n)), norm))
    h = sum(min(i, j) for i in partition for j in partition)
    assert (total, skew, shifted) == (4**h, 2**h, 2**h)
    print(f"Graphs lambda={partition}: total={total}, skew={skew}, "
          f"shifted={shifted}; expected Q^h={2**h}")


def check_ambient_lagrangians(n):
    """Independent enumeration in hyperbolic F4^(2n), without graph parametrization."""
    ring = Ring(1)

    def pairing(v, w):
        acc = 0
        for j in range(n):
            for a, b in [(v[j], w[n+j]), (v[n+j], w[j])]:
                acc = ring.add(acc, ring.mul(ring.star(a), b))
        return acc

    complementary = lagrangian = 0
    for vectors, sub, generators in submodules(ring, 2*n):
        if len(sub) != 4**n or any(any(vectors[i][:n]) and not any(vectors[i][n:])
                                   for i in sub):
            continue
        complementary += 1
        lagrangian += all(pairing(vectors[i], vectors[j]) == 0
                          for i in generators for j in generators)
    assert (complementary, lagrangian) == (4**(n*n), 2**(n*n))
    print(f"Independent ambient enumeration n={n}: complements={complementary}, "
          f"isotropic complements={lagrangian}")


def check_actual_unitary_shell():
    """Count lattices 2L <= M <= (1/2)L for the standard diagonal rank-two form.

    In (1/2)L / 2L the pairing is (x* y)/4 modulo O; maximal isotropic
    submodules have size |L/2L|=16. Group by the actual intersection, not just
    by its elementary divisor type. Some intersections admit no complement.
    """
    ring = Ring(2)
    by_intersection = Counter()
    candidate_lines = set()
    for vectors, sub, generators in submodules(ring, 2):
        base = frozenset(i for i, v in enumerate(vectors)
                         if all(x % 2 == 0 and x // ring.mod % 2 == 0 for x in v))
        if len(sub) == 4 and sub <= base:
            candidate_lines.add(sub)
        if len(sub) != len(base):
            continue
        def pair(v, w):
            return ring.add(*(ring.mul(ring.star(a), b) for a, b in zip(v, w)))
        if all(pair(vectors[i], vectors[j]) == 0 for i in generators for j in generators):
            by_intersection[base & sub] += 1
    counts = sorted(by_intersection[line] for line in candidate_lines)
    assert counts == [0, 0, 2, 2, 2], counts
    assert sum(by_intersection.values()) == 7
    print(f"Actual diagonal rank-2 dyadic shell: self-duals={sum(by_intersection.values())}, "
          f"nonidentity={sum(counts)}, five index-4 intersection fibres={counts}")


if __name__ == "__main__":
    for n, e in [(1, 3), (2, 1), (2, 2), (3, 1)]:
        check_quotients(n, e)
    for partition in [(1,), (2,), (3,), (1, 1), (2, 1), (3, 1), (2, 2)]:
        check_graphs(partition)
    for n in (1, 2):
        check_ambient_lagrangians(n)
    check_actual_unitary_shell()
