#!/usr/bin/env python3
"""Find the first prime realizing each small complete rational backward tree of 0.

This scans every prime in order, including ramified primes. A prime whose
component has a cycle, a unary node, or too many splits cannot be a match.
The basic tree functions are shared with verify.py.
"""
import argparse
from collections import defaultdict
from verify import LEAF, node, primes_through, shapes


def roots_mod_prime(value, prime):
    """All square roots, by Euler's criterion and Tonelli--Shanks (odd prime)."""
    value %= prime
    if prime == 2 or value == 0:
        return (value,)
    if pow(value, (prime - 1) // 2, prime) != 1:
        return ()
    if prime % 4 == 3:
        root = pow(value, (prime + 1) // 4, prime)
    else:
        odd = prime - 1
        two_part = 0
        while odd % 2 == 0:
            odd //= 2
            two_part += 1
        nonsquare = 2
        while pow(nonsquare, (prime - 1) // 2, prime) == 1:
            nonsquare += 1
        c = pow(nonsquare, odd, prime)
        residue = pow(value, odd, prime)
        root = pow(value, (odd + 1) // 2, prime)
        while residue != 1:
            power = 0
            test = residue
            while test != 1:
                test = (test * test) % prime
                power += 1
            assert 0 < power < two_part
            factor = pow(c, 1 << (two_part - power - 1), prime)
            root = (root * factor) % prime
            c = (factor * factor) % prime
            residue = (residue * c) % prime
            two_part = power
    assert root * root % prime == value
    return (root, prime - root)


class OtherComponent(Exception):
    """The actual backward component cannot be a requested finite full tree."""


def complete_tree(children, max_splits):
    visited = set()
    splits = 0

    def visit(value):
        nonlocal splits
        if value in visited:
            raise OtherComponent
        visited.add(value)
        preimages = children(value)
        if len(preimages) == 0:
            return LEAF
        if len(preimages) != 2 or splits == max_splits:
            raise OtherComponent
        splits += 1
        return node(visit(preimages[0]), visit(preimages[1]))

    try:
        return visit(0)
    except OtherComponent:
        return None


def brute_shape(prime, max_splits):
    """Independent graph check by breadth-first search and reversed-level folding."""
    predecessors = defaultdict(list)
    for r in range(prime):
        predecessors[(r * r - 3) % prime].append(r)
    queue = [0]
    seen = {0}
    split_count = 0
    for v in queue:
        children = predecessors[v]
        if len(children) == 1 or any(r in seen for r in children):
            return None
        if children:
            split_count += 1
            if split_count > max_splits:
                return None
            seen.update(children)
            queue.extend(children)
    folded = {}
    for v in reversed(queue):
        children = predecessors[v]
        folded[v] = node(*(folded[r] for r in children)) if children else LEAF
    return folded[0]


def shape_string(tree):
    if not tree:
        return '*'
    return '(' + ','.join(map(shape_string, tree)) + ')'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--size', type=int, default=5, help='largest number of split vertices')
    parser.add_argument('--bound', type=int, default=100000, help='stop scanning at this prime bound')
    parser.add_argument('--audit-all', action='store_true',
                        help='also check every tested prime by enumerating its full functional graph')
    args = parser.parse_args()
    if not 0 <= args.size <= 10 or args.bound < 2:
        parser.error('require size in [0,10] and bound >= 2')
    wanted = {tree for m in range(args.size + 1) for tree in shapes(m)}
    witnesses = {}
    checked = 0
    for p in primes_through(args.bound):
        tree = complete_tree(lambda v: roots_mod_prime(v + 3, p), args.size)
        checked += 1
        if args.audit_all:
            assert tree == brute_shape(p, args.size)
        if tree is None or tree in witnesses:
            continue
        assert tree in wanted
        # Independent directed-graph calculation, enumerating all residues.
        if not args.audit_all:
            assert tree == brute_shape(p, args.size)
        witnesses[tree] = p
        if len(witnesses) == len(wanted):
            break
    print('Least prime witnesses for complete backward trees of 0 under x^2 - 3.')
    print('Every prime is tested from 2 onward; * means a terminal vertex.')
    print('splits   least prime   unordered shape')
    for m in range(args.size + 1):
        for tree in shapes(m):
            value = witnesses.get(tree)
            result = str(value) if value is not None else '>'+str(args.bound)
            print(f'{m:6d}   {result:11}   {shape_string(tree)}')
    print(f'Found {len(witnesses)} of {len(wanted)} shapes after checking {checked} consecutive primes.')
    if args.audit_all:
        print('Every tested prime also passed the independent full-graph check.')


if __name__ == '__main__':
    main()
