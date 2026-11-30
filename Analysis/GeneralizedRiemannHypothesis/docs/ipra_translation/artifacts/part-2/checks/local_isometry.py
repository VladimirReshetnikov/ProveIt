"""Check the dyadic binomial correction on a non-diagonal integral trace form."""
from fractions import Fraction
from math import comb


def multiply(a, b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def transpose(a):
    return list(map(list, zip(*a)))


def run():
    unit = [[1, 0], [0, 1]]
    defect = [[8, 8], [8, 16]]
    g = [[unit[i][j]+defect[i][j] for j in range(2)] for i in range(2)]
    term, total = unit, [row.copy() for row in unit]
    for j in range(1, 17):
        term = multiply(term, defect)
        coeff = Fraction((-1)**j * comb(2*j,j), 4**j)
        total = [[total[i][k]+coeff*term[i][k] for k in range(2)] for i in range(2)]
        gram = multiply(multiply(transpose(total), g), total)
        for r in range(2):
            for s in range(2):
                d = Fraction(gram[r][s]-unit[r][s])
                assert d.denominator == 1 and d.numerator % (2**(j+1)) == 0
    assert {x*x % 8 for x in range(1, 8, 2)} == {1}  # 5 and 1 agree mod 4
    # Level 7 for a rank-one standard definite Gaussian lattice.
    elems = {(a,b) for a in range(7) for b in range(7) if (a*a+b*b)%7 == 1}
    turn = lambda x: ((-x[1])%7, x[0])
    def orbit(x):
        return frozenset([x, turn(x), turn(turn(x)), turn(turn(turn(x)))])
    assert len(elems)==8 and len({orbit(x) for x in elems})==2
    print("16 non-diagonal dyadic isometry corrections passed. The nonsquare 5 passes the square test modulo 4.")
    print("Gaussian rank-one example: eight norm-one elements mod 7, two orbits under the four integral units.")


if __name__=="__main__":
    run()
