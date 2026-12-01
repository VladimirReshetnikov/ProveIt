# Exact compiler and finite checks

The compiler implements the paper's transformation of an integer polynomial
`P(a,e,x)` into quadratic residuals, their sum of squares `Q`, and
`H = j + (1 + N) Q`. External natural-number parameters such as `a` enter the
polynomial constraints but are **not** physical occupation numbers and are not included
in `N`. Every monomial product chain begins with the switch `t`; all auxiliary
values therefore vanish on the baseline `t=e=x=0`, for every external parameter.
The final product is left in the quadratic output residual: a degree-`L`
monomial uses exactly `max(0,L-1)` auxiliaries. Both provided examples therefore
have five physical modes `(j,t,e,x,z)`; the second additionally has external `a`.

## Reproduce

Use Python 3.10 or newer and SymPy 1.12 or newer (the recorded run used SymPy
1.14.0). From this directory:

```sh
python3 -m pip install -r requirements.txt
python3 compiler.py example_square.json --output-dir generated/square
python3 compiler.py example_parameterized.json --output-dir generated/parameterized
python3 verify.py
python3 positive_sum_decoder.py
```

The JSON input supplies `parameters` (optional), `variables` (beginning with
`e`), and a list of integer coefficients and nonnegative exponent vectors.
Exponent vectors are ordered as `parameters + variables`. Repeated monomials
are combined. The examples are `P(e,x)=e-x^2` and `P(a,e,x)=e-a-x^2`.

## Included files

* `compiler.py`: generic transformation, sparse JSON export, readable formulas.
* `example_square.json`, `example_parameterized.json`: decidable demonstrations.
* `generated/square/compiled.json` and `compiled.txt`: quadratic residuals,
  quartic `Q`, and quintic `H` for the square example.
* `generated/parameterized/compiled.json` and `compiled.txt`: the same for the
  parameterized example; degrees are checked jointly in the parameter and modes.
* `verify.py`: symbolic identities, independent enumeration of auxiliary values,
  branch and gap checks, and exact rational partition checks.
* `positive_sum_decoder.py`: positive-weight c.e. decoding on a deliberately
  delayed enumeration of the squares, using certified interval arithmetic.
* `verification_results.json`: complete recorded check results.
* `generated/exact_dyadic_sums.json`: exact finite sums at `beta=log(2)`.
  A value recorded as numerator `h` and denominator exponent `k` means
  `Fraction(int(h,16), 2**k)`.

## What is verified

The symbolic checks establish that eliminating the auxiliary gates gives
exactly `tP`, that all residuals are at most quadratic, that `Q` is at most
quartic, and that `H` is at most quintic. A degree-eight source polynomial with
positive and negative coefficients, a nonzero constant, and repeated monomials
tests the general transformation. Baseline identities are checked symbolically
for every external parameter.
The square example's generated `Q` is also compared, as an exact polynomial
identity, with the five-variable formula printed in the paper.

Independent bounded enumeration varies auxiliary values instead of assigning
only their expected values. This tests for spurious roots and wiring errors.
Separate canonical-extension tests check the converse implication. Off the zero
set, `H >= N+1`; the vacuum and the energy-one baseline state are checked.
Regularized gap inequalities are tested at `epsilon=0,1/8,1,4`.

At `beta=log(2)`, all finite sums are exact rational numbers. The verifier checks
the partition decomposition on `N<=12`, and bounds the omitted remainder using

`(1/2) * sum_{n>L} binomial(n+m-1,m-1) * 2^(-n)`.

The square-series tail is bounded separately. The reported full partition
interval is a rigorous, deliberately modest finite-cutoff certificate; the
program does not pretend that its low cutoff produces high precision. It also
reports the larger cutoff at which the general tail bound would reach `2^-20`,
without enumerating that larger simplex.

The recorded optimized run checks 2,925 independent five-mode states (16 roots),
3,528 canonical square inputs, 4,032 parameterized inputs, and 6,188 states in
the `N<=12` partition sum. The exact remainder-tail bound there is `1607/4096`.
The certified full square-example partition interval is
`[53984685/16777216, 30283479/8388608]`, rounded outward. For five modes, the
general tail certificate reaches `2^-20` at occupation cutoff 36, requiring
749,398 states if that larger simplex were enumerated; that run is not claimed.

The decoder uses successive weight ratio `9/16 > 1/2`, so its correctness does
not rely on separated binary digits. A nonmember is reported only after the
**strict** residual upper bound is smaller than its positive weight. The
demonstration's interval oracle is computable because squares are decidable.

## Scope and limitations

These are finite exact checks and symbolic algebra, not an end-to-end Lean
formalization. The examples represent decidable sets; their partition functions
are computable and they do not have the universal example's noncomputability or
divergent-occupation conclusions. No numerical coefficients of the source
universal single-fold polynomial are supplied here. The generic compiler accepts
such a polynomial if supplied but does not establish that an arbitrary input is
single-fold or universal. The infinitary operator and computability theorems are
proved in the accompanying mathematical paper.
