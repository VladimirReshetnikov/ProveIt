"""Check the homogeneous finite-field pivot indicator on all small subspaces."""
from itertools import combinations, product
from math import prod
from marked_wedges import indices, minors


def leq(j, i):
    return all(a <= b for a, b in zip(j, i))


def indicator(q, rows, x, i):
    u = pow(x[i], q-1, q)
    return u*prod((u-pow(x[j], q-1, q)) % q
                  for j in range(len(rows)) if not leq(rows[j], rows[i])) % q


def test():
    for q, v, n in ((2,4,2), (3,3,2)):
        total = 0
        nonsingular = 0
        rows = indices(v, n)
        for coeffs in product(range(q), repeat=v*n):
            z = tuple(int(a) % q for a in minors(v, [coeffs[i*v:(i+1)*v] for i in range(n)]))
            nonzero = [j for j,x in enumerate(z) if x]
            target = [i for i in nonzero if all(leq(rows[j], rows[i]) for j in nonzero)]
            got = [i for i in range(len(rows)) if indicator(q, rows, z, i)]
            assert got == target
            assert len(target) == int(bool(nonzero))
            total += 1
            nonsingular += bool(nonzero)
        print(f"F_{q}, {v} by {n}: all {total} column matrices; {nonsingular} full rank.")
    # A modulus preserving only one minor can change a rank upper bound.
    assert [x % 3 for x in (1,3)] == [1,0]
    print("The line (1,3) has a different last pivot after reduction mod 3.")

if __name__ == "__main__":
    test()
