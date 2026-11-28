"""Exact checks for the joint resolvent basis and the phase formula.

Run with Python 3 and SymPy. Rescaling the coordinate forms keeps all
calculations over Q and Q(i). No square roots or floating point are used.
"""
from itertools import product
from math import prod
from random import Random

from sympy import I, Matrix, Rational, diag, eye, zeros


def require(equal, message):
    if not equal:
        raise ValueError(message)


def root_product(value, nodes):
    return prod(value - node for node in nodes)


def node_derivative(value, nodes):
    return root_product(value, [node for node in nodes if node != value])


def check(d, xs, ys, check_group):
    m, n = len(ys), len(xs)
    k = 2 * d + 1
    sign = (-1) ** m
    require(n == k + m, "rank relation")
    weights = [Rational(sign * root_product(x, ys), node_derivative(x, xs))
               for x in xs]
    target_gram = [Rational(-sign * node_derivative(y, ys), root_product(y, xs))
                   for y in ys]
    require(all(w * (-1)**i > 0 for i, w in enumerate(weights)), "source signs")
    require(all(w * (-1)**j > 0 for j, w in enumerate(target_gram)), "target signs")
    # Evaluations of z^a and (y_j-z)^(-1) at x_i.
    cols = Matrix([[x**a for a in range(k)] + [Rational(1, y-x) for y in ys]
                   for x in xs])
    form = diag(*weights)
    gram = cols.T * form * cols
    moments = [sum(w*x**a for x,w in zip(xs,weights)) for a in range(2*k-1)]
    hankel = Matrix(k, k, lambda a,b: moments[a+b])
    require(moments[:k] == [0]*(k-1)+[sign], "moments through order 2d")
    require(gram == diag(hankel, *target_gram), "full congruence")
    require(hankel.det() == (-1)**(k*(k-1)//2)*sign**k, "anti-triangular determinant")

    # Test bounds for the original Euclidean coordinates by squaring.
    radius = max([1] + [abs(x) for x in xs] + [y-x for x in xs for y in ys])
    for i, x in enumerate(xs):
        for a in range(k):
            require(abs(weights[i]) * x**(2*a) <= radius**(2*n), "chain size")
        for j, y in enumerate(ys):
            square = abs(weights[i]) / ((y-x)**2 * abs(target_gram[j]))
            require(square <= radius**(2*n), "resolvent size")
    if not check_group:
        return

    weight_matrix = cols.inv() * diag(*xs) * cols
    columns = eye(n)
    for a in range(k-1):
        require(weight_matrix[:,a] == columns[:,a+1], "shift")
    for j, y in enumerate(ys):
        require(weight_matrix[:,k+j] == y * columns[:,k+j] - columns[:,0], "pole relation")

    # Manufacture exact unitary matrices that lower the flag and mix in W.
    # L takes values in A_d. Its adjoint vanishes on b_0,...,b_d and W.
    lower = zeros(n)
    for a in range(d):
        lower[a, a+1] = 1+(a+1)*I
        for j in range(m):
            lower[a, k+j] = (-1)**(a+j)
    skew = lower - gram.inv() * lower.H * gram
    group = (eye(n) + skew/2) * (eye(n) - skew/2).inv()
    target = diag(*([1]*k + [(-1)**j * I for j in range(m)]))
    group = (group * target).applyfunc(lambda x: x.expand())
    require((group.H * gram * group - gram).applyfunc(lambda x: x.expand()) == zeros(n), "unitarity")
    diff = group - eye(n)
    adj_diff = (gram.inv() * diff.H * gram).applyfunc(lambda x: x.expand())
    for a in range(d+1):
        for i in range(a,n):
            require(diff[i,a] == 0 and adj_diff[i,a] == 0, "flag lowering")
    sigma = sum(diff[a,a+1] for a in range(d))
    inv_sigma = sum(adj_diff[a,a+1] for a in range(d))
    trace_weight = (weight_matrix * diff).trace()
    target_trace = sum(ys[j] * diff[k+j,k+j] for j in range(m))
    require((trace_weight - target_trace - sigma - inv_sigma.conjugate()).expand() == 0,
            "weighted trace and phase")
    require(diff.trace() == sum(diff[k+j,k+j] for j in range(m)), "ordinary trace")
    require(sigma + inv_sigma == 0, "first-superdiagonal character")
    for j in range(1,d+1):
        require(diff[k-1-j,k-j] == adj_diff[j-1,j].conjugate(), "dual flag coefficients")


def main():
    rng = Random(1628047)
    cases = group_cases = 0
    for d,m,trial in product(range(4), range(4), range(3)):
        n = 2*d+1+m
        xs = sorted(rng.sample(range(-60,-1), n), reverse=True)
        ys = sorted(rng.sample(range(25),m))
        do_group = d <= 2 and m <= 2 and trial == 0
        check(d, xs, ys, do_group)
        cases += 1
        group_cases += int(do_group)
    print(f"Passed {cases} exact rational basis cases and {group_cases} complex rational group cases.")


if __name__ == "__main__":
    main()
