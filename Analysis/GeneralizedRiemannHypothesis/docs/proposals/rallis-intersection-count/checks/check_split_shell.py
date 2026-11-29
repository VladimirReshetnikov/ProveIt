"""Check both exponent contributions in a finite split orbit at the rank boundary."""
from collections import Counter
from fractions import Fraction
from check_dyadic_shells import Ring, log_base_four, submodules


def main():
    # q=4, n=2, M=5. Work in (L/2L) scaled inside (L/4L).
    ring = Ring(2)
    counts = Counter()
    for vectors, lattice, _ in submodules(ring, 2):
        base = {i for i, vector in enumerate(vectors)
                if all(all(c % 2 == 0 for c in ring.coeffs(x)) for x in vector)}
        size_i = len(base.intersection(lattice))
        a = log_base_four(len(base) // size_i)
        b = log_base_four(len(lattice) // size_i)
        counts[a, b] += 1
    assert counts == {(0, 0): 1, (1, 0): 5, (0, 1): 5,
                      (2, 0): 1, (0, 2): 1, (1, 1): 20}
    tail = sum(Fraction(c, 32**(a+b)) for (a, b), c in counts.items() if a+b)
    assert tail == Fraction(171, 512) < Fraction(11, 25)
    print("Split q=4, n=2, M=5; lattices between 2L and (1/2)L")
    print("Counts grouped by (a,b):", sorted(counts.items()))
    print("Nonidentity mass in this finite box:", tail)


if __name__ == "__main__":
    main()
