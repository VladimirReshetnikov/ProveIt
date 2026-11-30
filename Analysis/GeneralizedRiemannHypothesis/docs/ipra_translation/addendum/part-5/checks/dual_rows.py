"""Exact tests for the archimedean/finite row pairing and weighted-support formula."""
from fractions import Fraction as F
from itertools import combinations, product


def rank(rows):
    matrix = [list(map(F,row)) for row in rows]
    if not matrix:
        return 0
    r = 0
    for j in range(len(matrix[0])):
        pivot = next((i for i in range(r,len(matrix)) if matrix[i][j]), None)
        if pivot is None:
            continue
        matrix[r], matrix[pivot] = matrix[pivot], matrix[r]
        factor = matrix[r][j]
        matrix[r] = [v/factor for v in matrix[r]]
        for i in range(r+1, len(matrix)):
            a = matrix[i][j]
            matrix[i] = [v-a*w for v,w in zip(matrix[i], matrix[r])]
        r += 1
    return r


def outside_weight(rows, weights, dimension):
    """Cocircuit minimum by rank-deficient tests."""
    return min(sum(w for i,w in enumerate(weights) if i not in chosen)
               for size in range(len(rows)+1)
               for chosen in combinations(range(len(rows)),size)
               if rank([rows[i] for i in chosen]) < dimension)


def hyperplane_weight(rows, weights, dimension):
    assert rank(rows) == dimension and dimension > 0
    return min(sum(w for r,w in zip(rows,weights) if rank(basis+[r]) == dimension)
               for indices in combinations(range(len(rows)),dimension-1)
               if rank(basis := [rows[i] for i in indices]) == dimension-1)


def valuation(value, p):
    if not value:
        return float("inf")
    numerator, denominator = F(value).as_integer_ratio()
    k = 0
    while numerator % p == 0:
        numerator //= p
        k += 1
    while denominator % p == 0:
        denominator //= p
        k -= 1
    return k


def main():
    rows = [(1,0),(0,1)]
    for a,b in product(range(1,5),repeat=2):
        # Pull each covector through the two distinct inverse gauges.
        weights = []
        for x,y in rows:
            s2 = min(valuation(x*2**a,2),valuation(y,2))
            s3 = min(valuation(x,3),valuation(y*3**b,3))
            weights.append(2**(2*s2)*3**(2*s3))
        assert hyperplane_weight(rows,weights,2) == min(4**a,9**b)
        for u,v in product(range(-3,4), repeat=2):
            x, y = 2**a*u, 3**b*v
            assert x*x + y*y >= sum(w for w,z in zip(weights,(x,y)) if z)
    rows3 = [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,1,1),(2,2,0)]
    for k in range(1,9):
        weights = [F(1+(k*i)%7,1+i%3) for i in range(len(rows3))]
        exact = outside_weight(rows3,weights,3)
        assert hyperplane_weight(rows3,weights,3) == exact
        for u in product(range(-2,3),repeat=3):
            if any(u):
                assert sum(w for r,w in zip(rows3,weights) if sum(a*b for a,b in zip(r,u))) >= exact
    print("Dual rows: 16 two-prime gauge pairs, 784 coordinate tests, 8 weighted row systems passed.")


    # Coordinates in the 2-form subspace are (a,b,0,0,0,a).
    # Its Plucker polynomial in order 12,13,14,23,24,34 equals a^2.
    for scale in range(1, 5):
        bound = 2**(4*scale)
        priced = [1, 1, bound]
        assert hyperplane_weight([(1,0),(1,0),(0,1)], priced, 2) == 2
        for a,b in product(range(-12,13), repeat=2):
            p12,p13,p14,p23,p24,p34 = a,b,0,0,0,a
            relation = p12*p34-p13*p24+p14*p23
            assert relation == a*a
            if (a or b) and relation == 0:
                assert sum(w for w,z in zip(priced,(p12,p34,p13)) if z) == bound
        witness = 2**(2*scale)
        assert witness*witness == bound
    print("Decomposable 2-form example: four gauge scales and all 2,500 sample vectors passed.")


if __name__ == "__main__":
    main()
