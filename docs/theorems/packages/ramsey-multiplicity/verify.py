#!/usr/bin/env python3
"""Exact finite checks for the incidence graph and the geometric race examples.

Run with Python 3 (standard library). The incidence data are Table 1 of the
OpenAI preprint. The race tests use K2 as a small seed where all joint
probabilities can be evaluated. They check the streak construction and its
one-colour bound. They do not construct the 35-vertex pattern's violating
host or verify the source theorem.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb


FACES = (
    (0, 1, 3), (0, 1, 9), (0, 2, 3), (0, 2, 9),
    (1, 3, 10), (1, 7, 10), (1, 7, 12), (1, 9, 12),
    (2, 3, 4), (2, 4, 9), (3, 4, 11), (3, 10, 11),
    (4, 8, 9), (4, 8, 11), (5, 6, 7), (5, 6, 11),
    (5, 7, 10), (5, 10, 11), (6, 7, 12), (6, 8, 11),
    (6, 8, 12), (8, 9, 12),
)
P = F(1, 2)  # Uniform vertex labels in K2.
PATH = ((0, 1), (1, 2))
CYCLE = ((0, 1), (1, 2), (2, 3), (3, 0))
EDGE = ((0, 1),)


def check_pattern():
    assert len(set(FACES)) == 22
    assert all(tuple(sorted(set(face))) == face and len(face) == 3
               for face in FACES)
    pairs = Counter(pair for face in FACES for pair in combinations(face, 2))
    assert len(pairs) == 33 and set(pairs.values()) == {2}
    neighbours = [set() for _ in range(35)]
    for j, face in enumerate(FACES, 13):
        for i in face:
            assert 0 <= i < 13
            neighbours[i].add(j)
            neighbours[j].add(i)
    seen = {0}
    stack = [0]
    while stack:
        for other in neighbours[stack.pop()] - seen:
            seen.add(other)
            stack.append(other)
    assert len(seen) == 35
    degrees = [len(row) for row in neighbours]
    assert sum(degrees) == 132 and degrees[13:] == [3] * 22
    missing = len(set(range(13)) - neighbours[13])
    assert missing == 10
    print("Incidence graph: 13 points, 22 faces, 35 vertices, 66 edges; connected.")
    print("Point degrees in label order:", *degrees[:13])
    print("33 point pairs each occur twice; adding 10 incidences at one face gives 76 edges.")


def miss_distribution(edges):
    """Distribution of failed K2 edges in one layer of vertex labels."""
    n = 1 + max(max(pair) for pair in edges)
    hist = Counter(sum(x[i] == x[j] for i, j in edges)
                   for x in product(range(2), repeat=n))
    return {k: F(count, 2**n) for k, count in hist.items()}


def direct_cdf(edges, layers, theta):
    """Enumerate all vertex labels up to and including the jittered layer.

    The threshold is u=p^layers*(p+(1-p)*theta). Earlier layers have to
    succeed. In the last layer, a failed edge passes with probability theta.
    """
    n = 1 + max(max(pair) for pair in edges)
    label_count = 2**(layers + 1)
    previous_bits = 2**layers - 1
    total = F(0)
    for x in product(range(label_count), repeat=n):
        diffs = [x[i] ^ x[j] for i, j in edges]
        if all((bits & previous_bits) == previous_bits for bits in diffs):
            total += theta**sum(bits < 2**layers for bits in diffs)
    return total / label_count**n


def factorized_cdf(hist, layers, theta):
    return hist[0]**layers * sum(mass * theta**k for k, mass in hist.items())


def integrated_race_bound(hist, a):
    """Return E[(1-max_e U_e)^a] exactly for a positive integer a.

    On u=p^n*v, p<=v<=1, the CDF is t^n * E[theta^K], where
    theta=(v-p)/(1-p) and K counts missing edges. Integrate against
    a*(1-u)^(a-1) du, summing n by the geometric series.
    """
    t = hist[0]
    result = F(0)
    for j in range(a):
        moment = F(0)
        for ell in range(j + 1):
            weight = comb(j, ell) * P**(j-ell) * (1-P)**ell
            moment += weight * sum(mass / (ell + k + 1)
                                   for k, mass in hist.items())
        moment *= 1-P
        result += a * (-1)**j * comb(a-1, j) * moment / (1-t*P**(j+1))
    return result


def exact_two_colour_race(edges):
    """Solve the exact two-colour equal-weight race on every edge subset.

    Comparing two uniformized streaks first compares their lengths. If the
    lengths tie, independent continuous jitters decide the edge fairly.
    """
    n = 1 + max(max(pair) for pair in edges)
    layer_laws = Counter()
    for labels in product(range(2), repeat=n):
        active = sum(1 << e for e, (i, j) in enumerate(edges)
                     if labels[i] != labels[j])
        layer_laws[active] += 1
    full = (1 << len(edges)) - 1

    @lru_cache(None)
    def win(mask):
        if mask == 0:
            return F(1)
        retry = F(0)
        resolved = F(0)
        for x, x_count in layer_laws.items():
            for y, y_count in layer_laws.items():
                if mask & (y & ~x):  # Competitor alone succeeds on an edge.
                    continue
                both = mask & x & y
                mass = F(x_count * y_count, 2**(2*n))
                if both == mask:
                    retry += mass
                else:
                    tied = bin(mask & ~(x | y)).count("1")
                    resolved += mass * win(both) / 2**tied
        return resolved / (1-retry)
    return win(full)


def check_race():
    for label, edges in (("single edge", EDGE), ("two-edge path", PATH),
                         ("four-cycle", CYCLE)):
        hist = miss_distribution(edges)
        for n in (0, 1, 2):
            for theta in (F(0), F(1, 3), F(1, 2), F(1)):
                assert direct_cdf(edges, n, theta) == factorized_cdf(hist, n, theta)
        at_three_eighths = factorized_cdf(hist, 1, F(1, 2))
        if label == "four-cycle":
            assert hist == {0: F(1, 8), 2: F(3, 4), 4: F(1, 8)}
            assert at_three_eighths == F(41, 1024)
        print(f"{label}: t(H,K2)={hist[0]}, Pr(all U <= 3/8)={at_three_eighths}")
        actual = exact_two_colour_race(edges)
        if edges in (EDGE, PATH):
            assert actual == F(1, 2**len(edges))
        print(f"  actual focal probability, two equal colours: {actual}")
        for a in (1, 2, 3):
            weight = F(1, 1+a)
            upper = integrated_race_bound(hist, a)
            if a == 1:
                assert actual <= upper
            if edges in (EDGE, PATH):
                # In a forest, independent fair vertex bits give independent
                # edge differences. Thus the U's on its edges are iid uniform.
                assert upper == F(1, comb(a+len(edges), a))
                assert weight**len(edges) <= upper
            else:
                # A K2 four-cycle has 0, 2, or 4 failures, with
                # generating polynomial (1+6z^2+z^4)/8. Integrating
                # that polynomial on the dyadic streak intervals gives
                # these reference fractions.
                expected = (F(16, 75), F(187, 2325), F(13616, 341775))
                assert upper == expected[a-1]
            print(f"  focal weight {weight}: race upper bound {upper}")
    print("All 36 direct joint-CDF checks and all exact integral checks passed.")


if __name__ == "__main__":
    check_pattern()
    check_race()
