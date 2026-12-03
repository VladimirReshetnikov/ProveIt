"""Check the index against independent full-product recomputation. Run python verify.py."""

from itertools import combinations, product
from math import prod
from random import Random

from coefficient_index import CoefficientIndex


def direct_value(roots, weights, p):
    # Track elementary symmetric functions by increasing the chosen subset size.
    e = [1] + [0] * len(roots)
    for i, root in enumerate(roots):
        for size in range(i + 1, 0, -1):
            e[size] = (e[size] + root * e[size - 1]) % p
    return sum((-1) ** i * w * term for i, (w, term) in enumerate(zip(weights[::-1], e))) % p


def explicit_subsets(roots, weights, p):
    n = len(roots)
    return sum(
        weights[n - size] * (-1) ** size * sum(prod(group) for group in combinations(roots, size))
        for size in range(n + 1)
    ) % p


def check(index, roots, weights, p, patch):
    edited = list(roots)
    for position, value in patch:
        edited[position] = value
    expected = direct_value(edited, weights, p)
    if len(edited) <= 5:
        assert explicit_subsets(edited, weights, p) == expected
    assert index.query(dict(patch)) == expected, (roots, weights, p, patch)
    value, gradient = index.query_with_gradient(reversed(patch))
    assert value == expected and set(gradient) == {i for i, _ in patch}
    for position, _ in patch:
        # The polynomial is affine in each separately labelled replacement root.
        # This finite difference is exact, including over F_2.
        edited[position] += 1
        assert gradient[position] == (direct_value(edited, weights, p) - expected) % p
        edited[position] -= 1
    return 1, len(patch)


def exhaustive(p, maximum_n):
    queries = derivatives = 0
    for n in range(maximum_n + 1):
        for roots in product(range(p), repeat=n):
            for weights in product(range(p), repeat=n + 1):
                index = CoefficientIndex(roots, weights, p)
                # A None distinguishes an unmentioned position from an explicit no-op.
                for assignments in product([None, *range(p)], repeat=n):
                    patch = [(i, value) for i, value in enumerate(assignments) if value is not None]
                    q, g = check(index, roots, weights, p, patch)
                    queries += q
                    derivatives += g
    return queries, derivatives


def randomized():
    rng = Random(20261203)
    queries = derivatives = 0
    for p in (2, 3, 5, 7, 17, 101, 65537):
        for _ in range(15):
            n = rng.choice([1, 3, 6, 12, 18, 25, 32])
            # A small base support deliberately supplies high-multiplicity jets.
            base_support = [rng.randrange(-2 * p, 2 * p) for _ in range(rng.randint(1, n))]
            roots = [rng.choice(base_support) for _ in range(n)]
            weights = [rng.randrange(-2 * p, 2 * p) for _ in range(n + 1)]
            index = CoefficientIndex(roots, weights, p)
            patches = [
                [],
                list(enumerate(roots)),
                list(enumerate(roots[::-1])),
                list(enumerate([0] * n)),
            ]
            for _ in range(6):
                positions = rng.sample(range(n), rng.randint(0, n))
                patches.append([(i, rng.randrange(-p, 2 * p)) for i in positions])
            for patch in patches:
                q, g = check(index, roots, weights, p, patch)
                queries += q
                derivatives += g
    return queries, derivatives


def invalid_inputs():
    index = CoefficientIndex([1, 2], [1, 4, 5], 7)
    for patch, expected in [([(0, 1), (0, 2)], ValueError), ([(-1, 1)], IndexError), ([(2, 1)], IndexError)]:
        try:
            index.query(patch)
        except expected:
            continue
        raise AssertionError(f"expected {expected.__name__} for {patch}")


if __name__ == '__main__':
    for label, counts in [
        ('exhaustive F_2, n=0..3', exhaustive(2, 3)),
        ('exhaustive F_3, n=0..2', exhaustive(3, 2)),
        ('seeded random cases', randomized()),
    ]:
        print(f'{label}: {counts[0]} patch values and {counts[1]} derivatives passed')
    invalid_inputs()
    print('invalid patch arguments rejected')
