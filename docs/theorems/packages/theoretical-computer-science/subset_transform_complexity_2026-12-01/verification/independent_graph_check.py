"""Independent finite checks of partition recursion and graph applications.

The convolution backend is deliberately naive. These checks concern identities,
including characteristic two, and do not test the imported fast-circuit theorem.
"""
from itertools import combinations
from math import factorial
import json
import random


def reduce(x, modulus):
    return x if modulus == 0 else x % modulus


def convolution(a, b, modulus):
    out = []
    for s in range(len(a)):
        t, value = s, 0
        while True:
            value += a[t] * b[s ^ t]
            if t == 0:
                break
            t = (t - 1) & s
        out.append(reduce(value, modulus))
    return out


def bell(c, modulus):
    assert c[0] == 0
    if len(c) == 1:
        return [1]
    half = len(c) // 2
    a0 = bell(c[:half], modulus)
    return a0 + convolution(c[half:], a0, modulus)


def connected_and_inverse(a, modulus):
    assert a[0] == 1
    if len(a) == 1:
        return [0], [1]
    half = len(a) // 2
    c0, h0 = connected_and_inverse(a[:half], modulus)
    c1 = convolution(a[half:], h0, modulus)
    h1 = [reduce(-x, modulus) for x in convolution(h0, c1, modulus)]
    return c0 + c1, h0 + h1


def partitions(mask):
    """Independent explicit enumeration of unordered set partitions."""
    if mask == 0:
        yield ()
        return
    v = mask & -mask
    for p in partitions(mask ^ v):
        yield (v,) + p
        for i in range(len(p)):
            yield p[:i] + (p[i] | v,) + p[i + 1:]


def product(values):
    answer = 1
    for value in values:
        answer *= value
    return answer


def graph_initialization(n, edges, modulus):
    weights = {(min(u, v), max(u, v)): w for u, v, w in edges}
    a = [1] * (1 << n)
    for v in range(n):
        p = [1] * (1 << v)
        for mask in range(1, 1 << v):
            bit = mask & -mask
            u = bit.bit_length() - 1
            p[mask] = reduce(p[mask ^ bit] * (1 + weights.get((u, v), 0)), modulus)
        for mask in range(1 << v):
            a[mask | (1 << v)] = reduce(a[mask] * p[mask], modulus)
    return a


def graph_bruteforce(n, edges, q, modulus):
    conn = [0] * (1 << n)
    potts = [0] * (1 << n)
    for s in range(1 << n):
        local = [(u, v, w) for u, v, w in edges if (s >> u) & (s >> v) & 1]
        for edge_mask in range(1 << len(local)):
            parents = list(range(n))

            def root(v):
                while parents[v] != v:
                    v = parents[v]
                return v

            weight = 1
            for e, (u, v, w) in enumerate(local):
                if edge_mask >> e & 1:
                    parents[root(u)] = root(v)
                    weight *= w
            k = len({root(v) for v in range(n) if s >> v & 1})
            if k == 1:
                conn[s] += weight
            potts[s] += q ** k * weight
        conn[s] = reduce(conn[s], modulus)
        potts[s] = reduce(potts[s], modulus)
    return conn, potts


def run():
    rng = random.Random(1532007)
    counts = {"partition_instances": 0, "graph_instances": 0, "compared_values": 0}
    for modulus in [0, 2, 3, 5, 7]:
        for n in range(7):
            for _ in range(8):
                a = [1] + [reduce(rng.randrange(-3, 4), modulus) for _ in range((1 << n) - 1)]
                c, h = connected_and_inverse(a, modulus)
                assert bell(c, modulus) == a
                assert convolution(a, h, modulus) == [1] + [0] * ((1 << n) - 1)
                for s in range(1, 1 << n):
                    direct = sum((-1) ** (len(pi) - 1) * factorial(len(pi) - 1) * product(a[t] for t in pi) for pi in partitions(s))
                    assert c[s] == reduce(direct, modulus)
                counts["partition_instances"] += 1
                counts["compared_values"] += 3 * (1 << n) - 1
        for n in range(1, 6):
            for _ in range(8):
                edges = [(u, v, rng.randrange(-2, 4)) for u, v in combinations(range(n), 2) if rng.randrange(4) != 0]
                a = graph_initialization(n, edges, modulus)
                c, _ = connected_and_inverse(a, modulus)
                for q in [-1, 0, 1, 2, 3]:
                    z = bell([reduce(q * x, modulus) for x in c], modulus)
                    direct_c, direct_z = graph_bruteforce(n, edges, q, modulus)
                    assert c == direct_c
                    assert z == direct_z
                    counts["graph_instances"] += 1
                    counts["compared_values"] += 2 * (1 << n)
    counts.update({"status": "passed", "seed": 1532007, "moduli": ["integers", 2, 3, 5, 7], "scope": "Finite identities only; naive convolution; no asymptotic claim verified computationally."})
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    run()
