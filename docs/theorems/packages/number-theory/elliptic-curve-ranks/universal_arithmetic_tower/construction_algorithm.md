# Certified search specification

This is an implementable mathematical algorithm, not an executed numerical
construction. The stage bounds are intentionally conservative. The search uses
only exact finite number-field algorithms and rigorous real enclosures; the
assumed density theorem proves termination but supplies no complexity bound.

Inputs: a finite set S of primes, a finite list F of rational elliptic curves
(in integral short Weierstrass form), and desired finite stage count k.

```
H = [1]
for i = 1, 2, ..., k:
    F_i = F plus the first i integral short Weierstrass models
          in a fixed effective enumeration of nonsingular models
    A = [twist(E,b) for E in F_i for b in H]
    M = 8 * factorial(i) * product(S) * product(abs(previous d_t))
          * product(abs(discriminant(E)) for E in F_i)
    D = 2**i
    height_exponent = D**2 + 2*i*D**3
    candidates = negative d < -1 with d == 1 (mod M), squarefree,
                 and some prime divisor p with p > 2**height_exponent
    # A dovetail is essential: a bad candidate can never certify nonvanishing.
    for precision_stage = 1, 2, ...:
        enumerate enough new d candidates (or interleave trial division)
        for the first precision_stage candidates already enumerated:
            for A0 in A:
                C = twist(A0,d)
                determine exact conductor N_C and root number w_C
                compute interval for Lambda_C(1) if w_C=+1,
                  otherwise Lambda_C'(1), of width <= 2**(-precision_stage)
                certify the corresponding nonzero if interval excludes zero
            if every curve has such a certificate:
                choose d_i = d (first successful candidate in fixed order)
                save certified intervals and arithmetic data
                break the dovetail
    H = H concatenated with [b*d_i for b in H]
return d_1,...,d_k
```

A negative d in the filter has a prime divisor p larger than the explicit
height bound; using a bit-length test avoids writing the enormous power of
2 as a decimal integer. The stage family is finite even though the infinite
tower is universal. The proof of density within the progression in the paper
is why the dovetail terminates. All candidates can be enumerated without an
oracle by trial division. The arithmetic code in this bundle does not implement
Tate's algorithm, modular L-function interval evaluation, or this search.

## Nonvanishing certificate

Compute modular coefficients a_n by exact local point counts and Euler factors.
Put c=2*pi/sqrt(N), F(x)=sum a_n exp(-c*n*x). For sign +, the target is
2*integral(F(x), x=1..infinity); for sign -, it is
2*integral(F(x)*log(x), x=1..infinity). Use |a_n| <= n^2 and log x <= x for x>=1.
For instance the tail after truncating the series is bounded by

    2 sum_{n>m} n^2 exp(-c*n) * (1/(c*n)+1/(c*n)^2).

Bound c below by a positive rational c0, and exp(-c0) above by a rational q<1;
then the sum is at most 2 sum_{n>m} q^n*(n/c0+1/c0^2), a geometric tail with a
closed-form rational bound. Truncating the integration interval similarly gives
an effective tail. Rational interval arithmetic on the finite integrals gives
arbitrarily small enclosures. Report a nonzero only if the interval excludes 0.

A certificate records d, exact factorization of |d|, all congruence checks,
all curve models, root signs, coefficient generation rule and interval bounds.
No computation of high analytic ranks is needed. The exact BSD theorem then
applies to every certified curve by the classical analytic-low-rank theorem.

## Field membership and height enumeration

For an algebraic number alpha, choose an integer H >= h_2(alpha). Construct K_H
by the algorithm. Test whether the minimal polynomial of alpha has a linear
factor over K_H; normality makes the root choice immaterial. This test is exact.
The stage height inequality guarantees that testing any later field is redundant.
