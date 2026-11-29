#!/usr/bin/env python3
"""Exact, finite regression examples. These are not proofs of the general theorems."""
from fractions import Fraction as Q
import json


def mat(rows):
    return [[Q(x) for x in row] for row in rows]


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def sub(a, b):
    return add(a, scale(-1, b))


def mul(a, b):
    return [[sum((x*y for x, y in zip(ar, bc)), Q(0))
             for bc in zip(*b)] for ar in a]


def kron(a, b):
    return [[x*y for x in ar for y in br] for ar in a for br in b]


def trace(a):
    return sum((a[i][i] for i in range(len(a))), Q(0))


def zero(a):
    return all(x == 0 for row in a for x in row)


def commutes(a, b):
    return mul(a, b) == mul(b, a)


def check_trace_examples():
    checked = 0
    for a, b in [(2, 1), (3, 1), (5, 2), (7, 3)]:
        for m in [1, 2, 3]:
            t = kron(eye(m), mat([[0, a], [b, 0]]))
            e = kron(eye(m), mat([[1, 0], [0, 0]]))
            j = eye(m)
            for i in range(m):
                j[i][i] = Q(i + 2)
                if i + 1 < m:
                    j[i][i+1] = Q(1)
            test = kron(j, eye(2))
            d, c = Q(b*b), Q(a*a, b*b) - 1
            assert c > 0 and d > 0
            assert mul(e, e) == e
            assert mul(t, transpose(t)) == scale(d, add(eye(2*m), scale(c, e)))
            assert commutes(test, t) and commutes(test, transpose(t))
            # Eigenvalues of the 2x2 block have modulus sqrt(a*b).
            # log((a*b)/b^2)/log(a^2/b^2) = 1/2.
            # Thus the zero-constant interpolant p(X)=X^2/(2*a*b) gives p(T)=I/2.
            pt = scale(Q(1, 2*a*b), mul(t, t))
            assert pt == scale(Q(1, 2), eye(2*m))
            assert e != pt
            assert not commutes(e, t)
            assert trace(mul(test, sub(e, pt))) == 0
            h = scale(Q(1, 2), add(test, transpose(test)))
            # K = i*K_im, and A=H+i*K=H-K_im; all arithmetic remains rational.
            k_im = scale(Q(1, 2), sub(transpose(test), test))
            assert transpose(h) == h
            assert transpose(k_im) == scale(-1, k_im)
            assert sub(h, k_im) == test
            assert commutes(h, t) and commutes(h, transpose(t))
            assert commutes(k_im, t) and commutes(k_im, transpose(t))
            if m > 1:
                assert not commutes(test, transpose(test))
                assert not commutes(h, k_im)
            checked += 1
    return checked


def check_augmentation():
    # Three DISTINCT dependent vectors all lie in the affine hyperplane x+y=1.
    columns = [(Q(1), Q(0)), (Q(0), Q(1)), (Q(1,2), Q(1,2))]
    coefficients = [Q(1), Q(1), Q(-2)]
    assert all(sum(v) == 1 for v in columns)
    assert all(sum(coefficients[j]*columns[j][i] for j in range(3)) == 0
               for i in range(2))
    assert sum(coefficients) == 0
    # Nonzero images and a left inverse for their total do not normalize each one.
    assert Q(1,3)*(1+2) == 1
    assert Q(1,3)*1 != 1 and Q(1,3)*2 != 1
    # In Q[eps]/eps^2, (a+b eps)^2 has coefficients (a^2, 2ab).
    # a^2=0 forces a=0 in a field, hence the eps coefficient cannot be 1.
    assert all(2*Q(0)*Q(b) == 0 for b in range(-5,6))


def check_cutoff_and_common_image():
    count = 0
    # This is the valuation contradiction used in the exact local cutoff.
    for p in [2, 3, 5, 7]:
        for r in range(1, 6):
            for s in range(1, 6):
                alpha, beta = Q(p**r), Q(p**s)
                sigma = 1 / max(alpha, beta)
                assert alpha * beta * sigma == min(alpha, beta) > 1
                count += 1
    # H=Q[X], evaluations at 1 and 2, terms h_n=X^n/4^n.
    # The two geometric sums are represented by one finite polynomial p=2(X+1)/3.
    def representative(x):
        return Q(2, 3)*(x+1)
    assert representative(1) == Q(4, 3)
    assert representative(2) == Q(2)
    for x in [Q(1), Q(2)]:
        ratio = x/4
        for n in range(26):
            partial = sum((ratio**i for i in range(n+1)), Q(0))
            assert partial == representative(x)*(1-ratio**(n+1))
    return count


if __name__ == '__main__':
    n = check_trace_examples()
    check_augmentation()
    v = check_cutoff_and_common_image()
    print(json.dumps({
        'status': 'pass', 'arithmetic': 'fractions.Fraction',
        'trace_examples': n, 'valuation_examples': v,
        'checks': ['line relation', 'idempotence', 'commutant closure',
                   'self-adjoint splitting', 'weighted trace equality',
                   'operator-equality counterexample', 'nonnormal test operators',
                   'noncommuting self-adjoint parts', 'augmentation counterexamples',
                   'cutoff valuation contradiction', 'simultaneous finite polynomial image'],
        'scope': 'Finite exact examples only; general proofs are in the report and Lean artifacts.'
    }, indent=2))
