"""Enumerate the first nontrivial shell for the diagonal form over Q_3(i).

For each line U over F_9, choose a projective lift u in O^2.
The intersection I is the inverse image of U-perp in L.
All extensions in this shell are I + O (u + 3w)/3.  Two lift
parameters w give the same lattice exactly when they agree modulo U-perp.
"""
from collections import Counter
from itertools import product


def add(z, w, m):
    return tuple((a+b) % m for a,b in zip(z,w))


def star_mul(z, w, m):
    a,b = z
    c,d = w
    return ((a*c+b*d) % m, (a*d-b*c) % m)


def pairing(u, v, m):
    return add(star_mul(u[0], v[0], m), star_mul(u[1], v[1], m), m)


def main():
    k = list(product(range(3), repeat=2))
    origins = [((1,0), t) for t in k] + [((0,0),(1,0))]
    fibre_sizes = []
    for u in origins:
        # The cross pairing with u labels F_9^2 / U-perp.
        classes = set()
        if pairing(u, u, 3) == (0,0):
            for w in product(k, repeat=2):
                v = [add(z, (3*x,3*y), 9) for z, (x,y) in zip(u,w)]
                if pairing(v, v, 9) == (0,0):
                    classes.add(pairing(u, w, 3))
        fibre_sizes.append(len(classes))
    assert Counter(fibre_sizes) == {0: 6, 3: 4}
    print("Rank-two standard Hermitian form over Q_3(i), residue size 9")
    print("Sizes of the ten index-nine intersection fibres:", sorted(fibre_sizes))
    print("Self-dual lattices in the shell a=1:", sum(fibre_sizes))


if __name__ == "__main__":
    main()
