"""Count actual compatible (1,1,2,1,1)-flags versus length-five Krylov vectors.

All 205065 partial flags in F_2^6 are visited. A flag with nonzero central
contraction has exactly one compatible pair of middle symbols in this field.
The independent right side uses the successive power vectors of A.
"""
from random import Random


def table(columns):
    values = [0]
    for column in columns:
        values += [v ^ column for v in values]
    return values


def dot(v, u):
    return (v & u).bit_count() % 2


def transpose(columns):
    return [sum(((col >> j) & 1) << i for i, col in enumerate(columns))
            for j in range(len(columns))]


def all_flags():
    # A flag consists of nested F1 and F2, and annihilators of F5 and F4.
    # Give each two-dimensional space a unique second vector modulo its line.
    lines_in_planes = [(v, u) for v in range(1, 64) for u in range(1, 64)
                       if u != v and u < (u ^ v)]
    return [(v,u,ell,t) for v,u in lines_in_planes for ell,t in lines_in_planes
            if not (dot(v,ell) or dot(v,t) or dot(u,ell) or dot(u,t))]


def check(columns, flags):
    a, dual = table(columns), table(transpose(columns))
    compatible = 0
    for v,u,ell,t in flags:
        # First/last adjacent grade maps are isomorphisms in F_2.
        if a[v] not in (u, u^v) or dual[ell] not in (t, t^ell):
            continue
        # A(F2) is in F4, A(F4) is in F5 by the previous dual test.
        if dot(ell, a[u]) or dot(t, a[u]):
            continue
        # A(F2/F1) gives the middle vector; t o A gives the middle covector.
        if dot(t, a[a[u]]):
            compatible += 1
    good_vectors = 0
    for v in range(1, 64):
        w, powers = v, []
        for _ in range(5):
            powers.append(w)
            w = a[w]
        good_vectors += len(set(table(powers))) == 32
    assert compatible == 2 * good_vectors, (columns, compatible, good_vectors)
    return compatible, good_vectors


if __name__ == '__main__':
    flags = all_flags()
    assert len(flags) == 205065
    rng = Random(70519)
    operators = {
        'nilpotent 6': [2,4,8,16,32,0],
        'nilpotent 5+1': [2,4,8,16,0,0],
        'nilpotent 4+2': [2,4,8,0,32,0],
        'companion X^6+X+1': [2,4,8,16,32,3],
    }
    for i in range(6):
        operators[f'seeded {i+1}'] = [rng.randrange(64) for _ in range(6)]
    for name, a in operators.items():
        f, v = check(a, flags)
        print(f'{name}: {f} compatible partial flags, {v} Krylov vectors')
