"""Exact Gaussian-integer tests for finite Gram and discriminant certificates."""
from collections import defaultdict
from itertools import product
import json

zero = (0, 0)
one = (1, 0)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def neg(a):
    return (-a[0], -a[1])


def conj(a):
    return (a[0], -a[1])


def mul(a, b):
    return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])


def mm(a, b):
    return tuple(add(mul(a[2*i], b[j]), mul(a[2*i+1], b[j+2]))
                 for i in range(2) for j in range(2))


def adjoint(a):
    return tuple(conj(a[k]) for k in (0, 2, 1, 3))


def det(a):
    return add(mul(a[0], a[3]), neg(mul(a[1], a[2])))


def inv_numer(a):
    return tuple(mul(conj(det(a)), x) for x in (a[3], neg(a[1]), neg(a[2]), a[0]))


def residue(a, d):
    return tuple((x % d, y % d) for x, y in a)


def test():
    entries = (zero, one, neg(one), (0, 1), (0, -1), (1, 1), (1, -1))
    groups = defaultdict(dict)
    total = transitions = nontrivial = 0
    for a in product(entries, repeat=4):
        delta = det(a)
        if delta == zero:
            continue
        q = mul(delta, conj(delta))[0]
        g = mm(adjoint(a), a)
        num = inv_numer(a)
        assert det(g) == (q, 0)
        assert mm(g, num) == tuple((q*x, q*y) for x,y in adjoint(a))
        key = residue(num, q)
        old = groups[g].get(key)
        if old is not None:
            c = mm(old, num)
            assert residue(c, q) == (zero,)*4
            assert residue(mm(a, inv_numer(old)), q) == (zero,)*4
            nontrivial += int(old != a)
            transitions += 1
        else:
            groups[g][key] = a
        total += 1
    # Over Z[i], |D_G| = |det G|^2. Enumerate the kernel of multiplication
    # by G on (Z[i]/q)^2 = ((1/q) Z[i]/Z[i])^2 for selected small q.
    enumerated = 0
    for g in groups:
        q = det(g)[0]
        if q > 5:
            continue
        cnt = 0
        for a,b,c,d in product(range(q), repeat=4):
            v = ((a,b), zero, (c,d), zero)
            if residue(mm(g, v), q) == (zero,)*4:
                cnt += 1
        assert cnt == q**2
        assert len(groups[g]) <= cnt**2
        enumerated += 1
    # Negative control: for (Z[i], |.|), modulus 2B does not always separate
    # elements of house at most B. Test success with m=2B+1 and B=0 as well.
    points = 0
    for b in range(25):
        grid = [(x,y) for x in range(-b,b+1) for y in range(-b,b+1)
                if x*x+y*y <= b*b]
        assert len(set(residue(grid, 2*b+1))) == len(grid)
        if b:
            assert residue(((b,0),), 2*b) == residue(((-b,0),), 2*b)
        points += len(grid)
    return {"nonsingular_gaussian_frames":total, "gram_matrices":len(groups),
            "coincident_codes_compared":transitions,
            "comparisons_of_different_frames":nontrivial,
            "discriminant_modules_enumerated":enumerated,
            "bounded_gaussian_integers_tested":points,
            "strict_modulus_negative_controls":24}


if __name__ == "__main__":
    print(json.dumps(test(), indent=2))
