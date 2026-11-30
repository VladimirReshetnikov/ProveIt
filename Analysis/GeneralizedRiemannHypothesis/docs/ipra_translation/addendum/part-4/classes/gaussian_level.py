"""The full rank-two Hermitian genus over Z[i] at principal level 3."""
from itertools import product

q = 3
field = tuple(product(range(q), repeat=2))
zero = (0,0)
one = (1,0)

def add(x,y):
    return ((x[0]+y[0])%q, (x[1]+y[1])%q)

def mul(x,y):
    return ((x[0]*y[0]-x[1]*y[1])%q,(x[1]*y[0]+x[0]*y[1])%q)

def bar(x):
    return (x[0], -x[1]%q)

def inner(x,y):
    return add(mul(bar(x[0]),y[0]), mul(bar(x[1]),y[1]))

def matmul(a,b):
    # Each matrix is a pair of column vectors.
    return tuple(tuple(add(mul(a[0][j],v[0]), mul(a[1][j],v[1]))
                       for j in range(2)) for v in b)

def main():
    vectors = [v for v in product(field, repeat=2) if inner(v,v) == one]
    group = {(v,w) for v in vectors for w in vectors if inner(v,w)==zero}
    stabilizer = {m for m in group if all(zero in v for v in m)}
    assert len(group)==96 and len(stabilizer)==32
    def label(x):
        return min(matmul(h,x) for h in stabilizer)
    labels = sorted({label(x) for x in group})
    assert len(labels)==3
    permutations = {tuple(labels.index(label(matmul(x,g))) for x in labels)
                    for g in group}
    assert len(permutations)==6
    print('Z[i]^2, principal level 3: reduced unitary group 96, global automorphisms 32')
    print('3 classes, trivial marked stabilizers, right permutation image S3')

if __name__=='__main__':
    main()
