"""Verify the sparse integral augmentation basis and its Gram determinant."""
from itertools import product

def det(a):
    a = [row.copy() for row in a]
    prev = 1
    for k in range(len(a)-1):
        assert a[k][k]  # Gram matrices below are positive definite.
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                numerator = a[i][j]*a[k][k]-a[i][k]*a[k][j]
                assert numerator % prev == 0
                a[i][j] = numerator//prev
        prev = a[k][k]
    return a[-1][-1]

def test(order, factors):
    indices = tuple(product(range(order), repeat=factors))
    edges = tuple(product(range(order-1), repeat=factors))
    def coefficient(index, edge):
        sign = 1
        for i,j in zip(index, edge):
            if i == j+1:
                sign = -sign
            elif i != j:
                return 0
        return sign
    cols = [dict((x,c) for x in indices if (c:=coefficient(x,j))) for j in edges]
    for column in cols:
        assert len(column) == 2**factors
        assert max(map(abs,column.values())) == 1
        for i in range(factors):
            sums = {}
            for x,c in column.items():
                ix = x[:i]+x[i+1:]
                sums[ix] = sums.get(ix,0)+c
            assert all(x == 0 for x in sums.values())
    gram = [[sum(c*b.get(x,0) for x,c in a.items()) for b in cols] for a in cols]
    # Consecutive differences span the integral arrays with zero coordinate sums.
    # On indices {0,...,l-2}^f their columns form a unit lower triangular matrix.
    for i, x in enumerate(edges):
        assert cols[i][x] == 1 and all(x not in col for col in cols[i+1:])
    assert det(gram) == order**(factors*(order-1)**(factors-1))
    return len(cols)

if __name__=='__main__':
    for order, factors in [(3,1),(3,3),(4,3),(6,2)]:
        rank = test(order, factors)
        print(f'cyclic order {order}, {factors} factors: rank {rank}, support {2**factors}, Gram determinant passed')
