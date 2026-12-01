#!/usr/bin/env python3
"""Exact integer-grid bounds for rational stick prefixes; NOT a dimension proof.

Choose rational prefixes with common denominator Q=2**bits. Any nonnegative
continuation summing to the remaining mass is allowed. A known prefix subsum
is an actual subsum regardless of the tail (take all tail digits zero). An
unknown full subsum lies in [prefix_sum,prefix_sum+tail]. At integer grid points,
we compute these inclusions exactly with Python integer bitsets. Approximate
intersection counts are counts of grid locations, not arbitrary real points.
The random rational prefixes are discretized illustrations, not exact GEM draws.
"""
import argparse
import random
from itertools import combinations
from math import log


def prefix_sums(weights):
    s = 1  # bit at index 0
    for w in weights:
        assert isinstance(w, int) and w >= 0
        s |= s << w
    return s


def dilate_right(s, r):
    """Union of shifts s<<j for 0<=j<=r in O(log(r+1)) shifts."""
    if r < 0:
        raise ValueError('negative radius')
    length = 1
    while 2 * length <= r + 1:
        s |= s << length
        length *= 2
    if length < r + 1:
        s |= s << (r + 1 - length)
    return s


def approximate_mask(s, radius, q):
    """Integer points within radius of an occupied integer point."""
    return (dilate_right(s, 2 * radius) >> radius) & ((1 << (q+1))-1)


def bounds(weights, q, radius):
    tail = q - sum(weights)
    assert tail >= 0
    s = prefix_sums(weights)
    # Including all of the tail gives another known actual subsum.
    inner = s | (s << tail)
    outer = dilate_right(s, tail)
    lower = approximate_mask(inner, radius, q)
    upper = approximate_mask(outer, radius, q)
    # Distance from an integer t to an interval with integer endpoints is
    # exactly its distance to the integer points of that interval.
    assert lower & ~upper == 0
    return lower, upper, tail


def self_test():
    for q in range(1, 16):
        for a in range(q+1):
            for b in range(q-a+1):
                weights = [a,b]
                sums = {sum(c) for i in range(3) for c in combinations(weights, i)}
                mask = prefix_sums(weights)
                assert mask == sum(1 << s for s in sums)
                tail = q-a-b
                for r in range(3):
                    lower, upper, _ = bounds(weights, q, r)
                    known = sums | {s+tail for s in sums}
                    brute_l = sum(1<<t for t in range(q+1) if any(abs(t-s)<=r for s in known))
                    brute_u = sum(1<<t for t in range(q+1) if any(s-r<=t<=s+tail+r for s in sums))
                    assert (lower,upper)==(brute_l,brute_u)
    print('Self-test: exact masks agree with brute force for all tested small prefixes.')


def rational_prefix(q, depth, rng):
    """Quantized uniform breaks; remaining integer mass is retained as tail."""
    remaining = q
    w = []
    for _ in range(depth):
        if remaining <= 1:
            break
        take = rng.randrange(1,remaining)
        w.append(take)
        remaining -= take
    return w


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bits', type=int, default=18)
    p.add_argument('--depth', type=int, default=12)
    p.add_argument('--seed', type=int, default=20261201)
    args = p.parse_args()
    assert 4 <= args.bits <= 23 and args.depth >= 1
    self_test()
    q = 1 << args.bits
    rng = random.Random(args.seed)
    prefixes = [rational_prefix(q,args.depth,rng) for _ in range(4)]
    print(f'Grid Q={q}, seed={args.seed}; only rational finite-prefix implications are certified.')
    for i, weights in enumerate(prefixes,1):
        print(f'prefix {i}: {weights}; tail={q-sum(weights)}/{q}')
    lo, hi = q//16, q-q//16
    interior = ((1 << (hi-lo+1))-1) << lo
    print(f'Interior integer-grid range: [{lo},{hi}] / {q}')
    print('radius_grid,k,lower_grid_locations,upper_grid_locations')
    for r in (64,16,4,1,0):
        lower = upper = interior
        for k, weights in enumerate(prefixes,1):
            l,u,_ = bounds(weights,q,r)
            lower &= l
            upper &= u
            assert lower & ~upper == 0
            print(f'{r},{k},{lower.bit_count()},{upper.bit_count()}')
    print('Dimension predictions (continuous model, not fitted from this example):')
    for k in range(1,5):
        print(f'k={k}: D={1-k*(1-log(2)):.12f}, dim={max(0,1-k*(1-log(2))):.12f}')

if __name__ == '__main__':
    main()
