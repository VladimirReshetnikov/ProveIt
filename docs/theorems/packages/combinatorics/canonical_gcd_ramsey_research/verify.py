#!/usr/bin/env python3
"""Finite independent checks of the encodings and constructions in paper.tex.
Standard library only. These checks do not prove the asymptotic results.
"""
from itertools import combinations, product
from math import gcd, prod, isqrt
import random


def same(xs):
    xs = list(xs)
    return all(x == xs[0] for x in xs[1:])


def canonical(xs):
    xs = tuple(xs)
    return same(xs) or len(set(xs)) == len(xs)


def sunflower(sets):
    return same(a & b for a, b in combinations(sets, 2))


def common_good(pairs):
    return sunflower([s for s, u in pairs]) and all(
        canonical(col) for col in zip(*(u for s, u in pairs)))


def augment(pair):
    s, u = pair
    return frozenset(("set", x) for x in s) | frozenset(
        ("color", i, x) for i, x in enumerate(u))


def good_int(tuples):
    return same(gcd(a, b) for (a, _), (b, _) in combinations(tuples, 2)) and all(
        canonical(col) for col in zip(*(u for a, u in tuples)))


def layers(n):
    s = set()
    p = 2
    while p * p <= n:
        j = 0
        while n % p == 0:
            n //= p
            j += 1
            s.add((p, j))
        p += 1
    if n > 1:
        s.add((n, 1))
    return frozenset(s)


def primes(n):
    ps = []
    p = 2
    while len(ps) < n:
        if all(p % q for q in ps if q <= isqrt(p)):
            ps.append(p)
        p += 1
    return ps


def avoids(family, r, predicate=common_good):
    return not any(predicate(tup) for tup in combinations(family, r))


def pad(family, k):
    return [(s | frozenset(("private", i, z) for z in range(k-len(s))), u)
            for i, (s, u) in enumerate(family)]


def join(a, b):
    return [(frozenset((0, x) for x in s) | frozenset((1, x) for x in t), u+v)
            for s, u in a for t, v in b]


def embed(family):
    universe = sorted(set().union(*(s for s, u in family)), key=repr)
    ps = primes(len(universe) + len(family))
    p = dict(zip(universe, ps))
    return [(ps[len(universe)+i] * prod(p[x] for x in s), u)
            for i, (s, u) in enumerate(family)]


def check_marker():
    # Every triple of distinct pairs, including repeated set and word projections.
    sets = [frozenset(x for i, x in enumerate(range(3)) if mask >> i & 1)
            for mask in range(8)]
    pairs = list(product(sets, product(range(2), repeat=2)))
    count = 0
    for r in [3, 4]:
        for tup in combinations(pairs, r):
            assert common_good(tup) == sunflower([augment(a) for a in tup])
            count += 1
    return count


def check_arithmetic():
    sets = {n: layers(n) for n in range(1, 81)}
    for a in sets:
        for b in sets:
            assert sets[a] & sets[b] == sets[gcd(a, b)]
    rng = random.Random(20261202)
    count = 0
    for d in range(4):
        words = {n: tuple(rng.randrange(5) for _ in range(d)) for n in range(1, 41)}
        for tup in combinations(range(1, 41), 3):
            nums = [(n, words[n]) for n in tup]
            pairs = [(sets[n], words[n]) for n in tup]
            assert good_int(nums) == common_good(pairs)
            # Explicitly check augmented-layer version too.
            assert good_int(nums) == sunflower([augment(x) for x in pairs])
            count += 1
    return 80**2, count


def check_products():
    # Padding is necessary in general. The gadget has repeated set components.
    f = [(frozenset([s]), (c,)) for s, c in product(range(2), repeat=2)]
    assert avoids(f, 3)
    g = [(frozenset(), (c,)) for c in range(2)]
    assert avoids(g, 3)
    padded = pad(g, 1)
    assert avoids(padded, 3)
    h = join(f, padded)
    assert len(h) == len(set(h)) == 8 and avoids(h, 3)
    h2 = join(h, f)
    assert len(h2) == len(set(h2)) == 32 and avoids(h2, 3)
    ints = embed(h2)
    assert len({a for a, u in ints}) == 32
    assert all(all(j == 1 for _, j in layers(a)) for a, _ in ints)
    for i, j, k in combinations(range(len(h2)), 3):
        ids = (i, j, k)
        assert common_good([h2[x] for x in ids]) == good_int([ints[x] for x in ids])
    # A nonuniform product can fail, so rank padding is not optional.
    f0 = [(frozenset(), ()), (frozenset({1}), ())]
    assert avoids(f0, 3) and not avoids(join(f0, f0), 3)
    assert avoids(join(pad(f0, 1), pad(f0, 1)), 3)
    return len(h2), max(a for a, _ in ints)


def check_cap():
    words = [(x, y, (x*x+y*y) % 3) for x, y in product(range(3), repeat=2)]
    assert avoids([(frozenset(), u) for u in words], 3)
    pairs = join([(frozenset(), u) for u in words], [(frozenset(), u) for u in words])
    assert len(pairs) == 81 and avoids(pairs, 3)
    return len(words), len(pairs)


def small_exact(n):
    """Enumerate subset/color partitions via restricted growth strings.
    A zero denotes omission; positive values are canonical color labels.
    At each step, prune only if the new vertex creates a forbidden triple.
    Computes F_3(n,0) and F_3(n,1), with a witness for the latter.
    """
    edges = {k: [(i,j) for i,j in combinations(range(1,k),2)
                 if gcd(i,j)==gcd(i,k)==gcd(j,k)] for k in range(1,n+1)}
    def solve(colored):
        labels = [0]*(n+1)
        best = 0
        witness = []
        def rec(k, top, count):
            nonlocal best, witness
            if count+n-k+1 <= best:
                return
            if k == n+1:
                best = count
                witness = [(i,labels[i]) for i in range(1,n+1) if labels[i]]
                return
            for c in range(1, top+2 if colored else 2):
                if any(labels[i] and labels[j] and
                       (not colored or canonical([labels[i],labels[j],c]))
                       for i,j in edges[k]):
                    continue
                labels[k] = c
                rec(k+1,max(top,c),count+1)
            labels[k] = 0
            rec(k+1,top,count)
        rec(1,0,0)
        return best,witness
    plain,_ = solve(False)
    colored,wit = solve(True)
    assert plain <= colored <= n
    assert avoids([(a,(c,)) for a,c in wit],3,good_int)
    return plain,colored,wit


def main():
    print('Marker equivalence checked on',check_marker(),'distinct-pair tuples.')
    a,b=check_arithmetic()
    print('Prime-layer identity checked on',a,'ordered pairs; canonical gcd identity on',b,'triples.')
    n,m=check_products()
    print('Mixed products, private padding, and squarefree embedding:',n,'integers; maximum',m)
    a,b=check_cap()
    print('Ternary cap-set word gadget and its square:',a,b,'words.')
    print('Exact finite extremal values (exhaustive restricted-growth search):')
    print('N  F_3(N,0)  F_3(N,1)  canonical avoiding witness (integer, color)')
    for n in range(1,11):
        a,b,wit=small_exact(n)
        print(n,a,b,wit)
    print('All finite checks passed. No asymptotic proof is inferred from these tests.')

if __name__ == '__main__':
    main()
