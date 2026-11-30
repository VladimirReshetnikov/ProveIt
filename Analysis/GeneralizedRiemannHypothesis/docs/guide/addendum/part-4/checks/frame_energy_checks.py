#!/usr/bin/env python3
"""Finite exact checks of the nonfree frame and filtered residual examples."""
from decimal import Decimal, localcontext
from fractions import Fraction as F

N = 4
d = 23


def matrix(rule):
    return [[rule(i, j) for j in range(N)] for i in range(N)]


def scale(c, a):
    return matrix(lambda i, j: c * a[i][j])


def add(a, b):
    return matrix(lambda i, j: a[i][j] + b[i][j])


def mul(a, b):
    return matrix(lambda i, j: sum(a[i][k] * b[k][j] for k in range(N)))


def trans(a):
    return matrix(lambda i, j: a[j][i])


def blocks(a):
    return matrix(lambda i, j: a[i % 2][j % 2] if i // 2 == j // 2 else 0)


def outer(v):
    return matrix(lambda i, j: v[i] * v[j])


def gram_decomposition(x, slack):
    # Round a real Cholesky factor, and then check the integer residual exactly.
    with localcontext() as ctx:
        ctx.prec = 60
        lower = matrix(lambda i, j: Decimal(0))
        for i in range(N):
            for j in range(i + 1):
                t = Decimal(int(x[i][j])) - (slack if i == j else 0)
                t -= sum(lower[i][k] * lower[j][k] for k in range(j))
                lower[i][j] = t.sqrt() if i == j else t / lower[j][j]
        z = matrix(lambda i, j: round(lower[i][j]))
    remainder = add(x, scale(-1, mul(z, trans(z))))
    answer = [(1, [z[i][j] for i in range(N)]) for j in range(N)]
    for i in range(N):
        diagonal = remainder[i][i] - sum(abs(v) for j, v in enumerate(remainder[i]) if j != i)
        assert diagonal >= 0
        answer.append((int(diagonal), [int(k == i) for k in range(N)]))
        for j in range(i + 1, N):
            entry = remainder[i][j]
            if entry:
                sign = 1 if entry > 0 else -1
                answer.append((int(abs(entry)), [int(k == i) + sign * int(k == j)
                                                  for k in range(N)]))
    return answer


def main():
    # L=(2, omega)^2, omega=(1+sqrt(-23))/2, h(x,x)=sum |x_j|^2/2.
    eye = matrix(lambda i, j: int(i == j))
    gram = blocks([[2, F(1, 2)], [F(1, 2), 3]])
    a = blocks([[-1, -6], [4, 1]])
    assert mul(a, a) == scale(-d, eye)
    gram_inverse_half = scale(F(1, d), blocks([[6, -1], [-1, 4]]))
    assert mul(gram_inverse_half, gram) == scale(F(1, 2), eye)

    def conjugate(x):
        return mul(a, mul(x, trans(a)))

    def kernel(x):
        return add(scale(d, x), scale(-1, conjugate(x)))

    def frame_operator(x):
        return mul(add(x, scale(F(1, d), conjugate(x))), gram)

    signed = blocks([[-1, 0], [0, 1]])
    large_kernel = kernel(matrix(lambda i, j: 10**9 * (i + j + i * j)))
    signed = add(signed, large_kernel)
    assert frame_operator(signed) == eye
    length = 10**8
    t = scale(length, gram_inverse_half)
    u = add(scale(length, signed), scale(-1, t))
    z = matrix(lambda i, j: round(F(u[i][j], 2 * d)))
    x = add(scale(length, signed), scale(-1, kernel(z)))
    assert frame_operator(x) == scale(length, eye)
    prescribed = [3, 5, 7, 11]
    x_reduced = add(x, scale(-1, outer(prescribed)))
    cols = gram_decomposition(x_reduced, Decimal(length) / Decimal(100))
    cols.append((1, prescribed))
    reconstructed = matrix(lambda i, j: sum(c * v[i] * v[j] for c, v in cols))
    assert reconstructed == x
    assert frame_operator(reconstructed) == scale(length, eye)
    print(f"Nonfree-ideal model: rank 4, length {length}, prescribed vector included.")
    print(f"Integer Gram reconstruction verified with {len(cols)} weighted columns.")

    delta = F(1, 100)
    v = [1 + delta, 1 - delta]
    scalar = sum(v) / sum(t * t for t in v)
    error = sum((1 - scalar * t) ** 2 for t in v)
    assert error == 2 * delta**2 / (1 + delta**2)
    assert sum((1 - t) ** 2 for t in v) == 2 * delta**2
    print(f"Optimal scalar {scalar}; squared Hilbert-Schmidt residual {error}.")


if __name__ == "__main__":
    main()
