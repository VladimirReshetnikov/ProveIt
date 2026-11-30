# Rational short-determinant test

Run with Python 3.9 or newer and its standard library.

    python3 short_height.py two_dimensional.json
    python3 short_height.py plucker.json
    python3 check.py

The JSON fields are `gram`, `budget`, `threshold`, and optionally `gauges`
and `equations`. Scalars are integers or rational strings such as `"3/5"`.
The Gram matrix is symmetric positive definite. Each gauge at a distinct prime
is an invertible square rational matrix of the same size. At every other
prime the gauge is the identity or an integral unit with integral inverse.
Budget is the multiplicative cost W >= 1. Threshold is a strict positive
upper bound on the squared norm of a sought nonzero rational vector.

A cone equation is a list of monomials `[coefficient,[exponents...]]`
with equal total degree. The six coordinates in the Plücker example are
ordered 12, 13, 14, 23, 24, 34. See the report's exact minimum theorem for
the completeness proof. A rejected scan exhausts its derived finite box.
A passing scan returns a witness at the original budget and its squared
norm. The output does not optimize the witness once the threshold is met.
