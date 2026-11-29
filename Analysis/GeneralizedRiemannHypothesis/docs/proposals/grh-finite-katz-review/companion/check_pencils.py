"""Exact tests of the affine-pencil bound using SymPy 1.14 or later."""
from itertools import product
from random import Random
from sympy import Matrix, diag, expand, eye, zeros, symbols
from sympy.polys.matrices import DomainMatrix

def degree(A):
    # Rank of the flattened powers I,..,A^(N-1) over the fraction field.
    N = A.rows
    columns = []
    power_A = eye(N)
    for _ in range(N):
        columns.append(power_A.reshape(N*N, 1))
        power_A = (power_A*A).applyfunc(expand)
    return DomainMatrix.from_Matrix(Matrix.hstack(*columns)).to_field().rank()

def check(B, labels):
    n = B.rows
    t, z = symbols("t z")
    C = diag(*labels)
    U = C + z*B
    Y = (t*eye(n) - C)*B.inv()
    degrees = []
    V_numer = eye(n)
    for c in sorted(set(labels)):
        ix = [j for j, L in enumerate(labels) if L == c]
        degrees.append(degree(B.extract(ix, ix)))
        V_numer = V_numer * (U - c*eye(n))
    V0 = V_numer.applyfunc(lambda x: expand(x).coeff(z,1))
    assert V_numer.subs(z,0) == zeros(n)
    for i, j in product(range(n), repeat=2):
        if labels[i] == labels[j]:
            scale = 1
            for other in set(labels)-{labels[i]}:
                scale *= labels[i]-other
            assert V0[i,j] == scale * B[i,j]
        else:
            assert V0[i,j] == 0
    d = degree(Y)
    assert d == degree(U)
    assert d >= sum(degrees)
    return degrees, d

def main():
    fixed = [
        (eye(4),[0,0,1,1]),
        (diag(Matrix([[2,1],[0,2]]),Matrix([[1,1],[0,1]])), [0,0,1,1]),
        (Matrix([[2,1,0],[0,2,1],[1,0,3]]), [0,0,1]),
        (Matrix([[1,0,2],[0,1,1],[1,1,1]]), [0,0,1]),
    ]
    for i, (B, labels) in enumerate(fixed, 1):
        subdegrees, d = check(B,labels)
        print(f"Example {i}: block degrees {subdegrees}, pencil degree {d}")
    rng = Random(906671)
    count = 0
    for labels in [[0,0,1],[0,1,2],[0,0,1,1],[0,1,1,2]]:
        for trial in range(5):
            N = len(labels)
            while True:
                B = Matrix(N,N,[rng.randrange(-2,3) for _ in range(N*N)])
                if B.det():
                    break
            check(B,labels)
            count += 1
    print(f"{count} further rational matrices passed both pencil degree and block checks.")
if __name__ == "__main__":
    main()
