#!/usr/bin/env python3
"""Exact binary-tree checks and finite-prime observations for f(x) = x^2 - 3.

Run with Python 3.9 or newer. The empty tuple is a leaf. An internal
vertex is a pair of child shapes, sorted to forget their left-right order.
Sizes always count internal vertices. No third-party packages are used.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt

LEAF = ()


def node(left, right):
    return (left, right) if left <= right else (right, left)


@lru_cache(None)
def shapes(size):
    if size == 0:
        return (LEAF,)
    smaller = set()
    for left_size in range(size):
        right_size = size - 1 - left_size
        for left in shapes(left_size):
            for right in shapes(right_size):
                smaller.add(node(left, right))
    return tuple(sorted(smaller))


@lru_cache(None)
def internal_vertices(tree):
    return 0 if not tree else 1 + sum(map(internal_vertices, tree))


@lru_cache(None)
def automorphisms(tree):
    if not tree:
        return 1
    left, right = tree
    return (1 + (left == right)) * automorphisms(left) * automorphisms(right)


def tested_vertices(tree, remaining):
    """Number of fixed vertices whose local child permutation is observed."""
    if remaining == 0:
        return 0
    return 1 + sum(tested_vertices(child, remaining - 1) for child in tree)


@lru_cache(None)
def terminal_probability(tree):
    """Unordered probability from independent fair child swaps at fixed vertices."""
    if not tree:
        return Fraction(1, 2)
    left, right = tree
    orderings = 1 if left == right else 2
    return Fraction(orderings, 2) * terminal_probability(left) * terminal_probability(right)


def check_catalan(max_size):
    print('Exact probabilities of complete finite trees')
    print('internal vertices   unordered shapes   total probability')
    for size in range(max_size + 1):
        total = Fraction()
        plane_trees = 0
        for tree in shapes(size):
            symmetries = automorphisms(tree)
            embeddings, remainder = divmod(2**size, symmetries)
            assert remainder == 0
            plane_trees += embeddings
            probability = terminal_probability(tree)
            assert probability == Fraction(1, 2**(size + 1) * symmetries)
            total += probability
        catalan = comb(2 * size, size) // (size + 1)
        assert plane_trees == catalan
        assert total == Fraction(catalan, 2**(2 * size + 1))
        print(f'{size:17d}   {len(shapes(size)):16d}   {total}')


def fixed_images(height, mask):
    """Direct vertex action. Bit v-1 swaps the children of source vertex v."""
    image = {1: 1}
    for source in range(1, 2**height):
        swap = (mask >> (source - 1)) & 1
        for side in (0, 1):
            image[2 * source + side] = 2 * image[source] + (side ^ swap)
    return frozenset(vertex for vertex, target in image.items() if vertex == target)


def fixed_shape(fixed, vertex=1):
    left = 2 * vertex
    if left not in fixed:
        assert left + 1 not in fixed
        return LEAF
    assert left + 1 in fixed
    return node(fixed_shape(fixed, left), fixed_shape(fixed, left + 1))


def level_counts(fixed, height):
    return tuple(sum(2**j <= x < 2**(j + 1) for x in fixed) for j in range(height + 1))


def survival_probabilities(depth):
    survival = [Fraction(1)]
    for _ in range(depth):
        previous = survival[-1]
        survival.append(previous - previous**2 / 2)
    return survival


@lru_cache(None)
def plane_embeddings(tree, position=1):
    """All image sets of the unordered shape, placed at a fixed heap vertex."""
    if not tree:
        return (frozenset((position,)),)
    embeddings = set()
    for first, second in (tree, tree[::-1]):
        for left in plane_embeddings(first, 2 * position):
            for right in plane_embeddings(second, 2 * position + 1):
                embeddings.add(frozenset((position,)) | left | right)
    return tuple(embeddings)


def signed_leaf_terms(embedded):
    """Inclusion-exclusion for forbidding the child pair under each terminal."""
    terms = [(embedded, 1)]
    for vertex in sorted(embedded):
        if 2 * vertex not in embedded:
            children = {2 * vertex, 2 * vertex + 1}
            terms += [(placed | children, -sign) for placed, sign in terms]
    return terms


def fourier_weight(wanted, fixed):
    """Signed terminal-character expansion of the weight of one plane shape."""
    size = internal_vertices(wanted)
    leaf_count = size + 1
    character_sum = 0
    for placed in plane_embeddings(wanted):
        if not placed <= fixed:
            continue
        # Each image admits |Aut(T)| distinct assignments of domain vertices.
        # Expand every subset character separately, including the empty subset.
        signs = [1]
        for vertex in sorted(placed):
            if 2 * vertex in placed:
                continue
            swap_sign = 1 if 2 * vertex in fixed else -1
            signs += [-swap_sign * sign for sign in signs]
        character_sum += automorphisms(wanted) * sum(signs)
    return Fraction(character_sum, 2**(size + leaf_count))


def check_finite_group():
    height = 3
    group_size = 2**(2**height - 1)
    histogram = Counter()
    ordered_embeddings = {}
    survive = [0] * (height + 1)
    # A leaf at depth height is untested. Check complete shapes only when
    # their last pair of possible children still fits into the group action.
    term_lists = {}
    for size in range(2**(height - 1)):
        for tree in shapes(size):
            embeddings = plane_embeddings(tree)
            if all(max(placed) < 2**height for placed in embeddings):
                term_lists[tree] = [term for placed in embeddings for term in signed_leaf_terms(placed)]
    for mask in range(group_size):
        fixed = fixed_images(height, mask)
        tree = fixed_shape(fixed)
        histogram[tree] += 1
        for wanted, terms in term_lists.items():
            signed_sum = sum(sign for placed, sign in terms if placed <= fixed)
            assert signed_sum == int(wanted == tree)
            expected_weight = Fraction(automorphisms(wanted), 2**internal_vertices(wanted))
            assert fourier_weight(wanted, fixed) == (expected_weight if wanted == tree else 0)
        ordered_embeddings.setdefault(tree, set()).add(fixed)
        for j, width in enumerate(level_counts(fixed, height)):
            survive[j] += (width != 0)
    for tree, count in histogram.items():
        internal = internal_vertices(tree)
        embeddings, remainder = divmod(2**internal, automorphisms(tree))
        assert remainder == 0
        assert embeddings == len(ordered_embeddings[tree])
        expected = Fraction(embeddings, 2**tested_vertices(tree, height))
        assert expected == Fraction(count, group_size)
    survival = survival_probabilities(height)
    assert [Fraction(x, group_size) for x in survive] == survival
    print(f'\nExhausted all {group_size} automorphisms at height {height}.')
    print(f'Checked leaf inclusion-exclusion and quadratic-sign Fourier weights on all')
    print(f'{len(term_lists)} complete shapes of height < {height}, for every automorphism.')
    print(f'Checked all {len(histogram)} truncated shapes, their distinct plane embeddings,')
    print('and all level survival probabilities: ' + ', '.join(map(str, survival)) + '.')


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for prime in range(2, isqrt(limit) + 1):
        if sieve[prime]:
            start = prime * prime
            sieve[start::prime] = bytes((limit - start) // prime + 1)
    return (p for p in range(2, limit + 1) if sieve[p])


def ramifies_within(prime, depth):
    value = 0
    for _ in range(depth):
        value = (value * value - 3) % prime
        if value == 0:
            return True
    return False


def modular_tree(prime, depth):
    # Each nonzero square has one representative root in [1, (p-1)/2].
    root = {r * r % prime: r for r in range(1, (prime + 1) // 2)}
    widths = [0] * (depth + 1)

    def visit(value, level):
        widths[level] += 1
        if level == depth:
            return LEAF
        target = (value + 3) % prime
        assert target != 0  # the critical orbit was screened
        if target not in root:
            return LEAF
        child = root[target]
        return node(visit(child, level + 1), visit(prime - child, level + 1))

    return visit(0, 0), widths


def check_primes(limit, depth):
    survivors = [0] * (depth + 1)
    complete = Counter()
    excluded = []
    good = 0
    for p in primes_through(limit):
        if p == 2 or ramifies_within(p, depth):
            excluded.append(p)
            continue
        good += 1
        tree, widths = modular_tree(p, depth)
        for j, width in enumerate(widths):
            survivors[j] += (width != 0)
        # When no depth-d vertex survives, every displayed leaf was tested.
        if widths[-1] == 0:
            complete[internal_vertices(tree)] += 1
    if good == 0:
        print('No good primes in this range.')
        return
    print(f'\nObserved rational preimages for f(x) = x^2 - 3, primes <= {limit}.')
    print(f'Common sample: {good} good primes. Excluded: ' + ', '.join(map(str, excluded)) + '.')
    print('level   surviving primes   observed fraction   model probability')
    for j, probability in enumerate(survival_probabilities(depth)):
        print(f'{j:5d}   {survivors[j]:16d}   {survivors[j]/good:17.6f}   {float(probability):17.6f}')
    print('\nComplete trees by size (all shapes of size m < depth are resolved)')
    print('size   primes with this size   observed fraction   model probability')
    for m in range(depth):
        probability = Fraction(comb(2 * m, m), (m + 1) * 2**(2 * m + 1))
        print(f'{m:4d}   {complete[m]:21d}   {complete[m]/good:17.6f}   {float(probability):17.6f}')
    print('The finite-prime observations are illustrative; no density assertion is tested by tolerance.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=10000, help='include primes up to this bound')
    parser.add_argument('--depth', type=int, default=6, help='maximum preimage level (1 through 12)')
    parser.add_argument('--size', type=int, default=10, help='maximum Catalan size (0 through 14)')
    args = parser.parse_args()
    if args.bound < 2 or not 1 <= args.depth <= 12 or not 0 <= args.size <= 14:
        parser.error('require bound >= 2, depth in [1,12] and size in [0,14]')
    check_catalan(args.size)
    check_finite_group()
    check_primes(args.bound, args.depth)


if __name__ == '__main__':
    main()
