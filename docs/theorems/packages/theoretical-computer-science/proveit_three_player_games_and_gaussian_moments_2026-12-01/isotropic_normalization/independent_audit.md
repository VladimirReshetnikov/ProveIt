# Independent mathematical audit

Audited manuscript: `gaussian_moment_hierarchy.tex`, **Gaussian moments with
hard normalization**. This review checks the mathematical deductions; it is
not a proof-assistant certificate or a claim of historical novelty.

**Outcome: no gap found in the stated construction or reductions.** The
superpolynomial arithmetic conclusion remains conditional on the explicitly
imported permanent lower bound. The analytic construction and exact moment
identities do not need that recent premise.

## Quadrature and weighted moments

- Pairing the symmetric nodes of the `2L`-point Gauss–Legendre rule gives
  an `L`-node positive rule for `ds/(2 sqrt(s))` exact through degree
  `2L-1`. The normalization of the weights is correct.
- With `a_L=2^(-2L) binom(4L,2L)`, the polynomial
  `P_(2L)(sqrt(s))/a_L` is monic of degree L. Subtracting its square
  from `s^(2L)` leaves degree at most `2L-1`. Its squared norm is
  `1/((4L+1)a_L^2)`. Consequently the first error constant is exactly
  `rho_L=a_L^(-2)=2^(4L)/binom(4L,2L)^2`.
- Gaussian rescaling gives
  `E[G^(2j) q_0(G)^2]=(2j+1)!! sum_l w_l s_l^j`.
  This proves the stated matching and next-moment identities, including
  the normalization `E q_0(G)^2=1`.
- The formula
  `w_l=2^(4L-1)/(s_l(1-s_l)Q_L'(s_l)^2)` follows from the usual
  Gauss–Legendre weights and the chain rule. No factor of two is missing.

## Explicit analytic bounds

The coefficient bound for `Q_L(s)=2^(2L)P_(2L)(sqrt(s))` is valid with
`H_L=2^(6L)`. Its nonzero integer constant coefficient gives
`s>=1/(LH_L)`, while its value at one and the derivative bound give
`1-s>=2/(H_LL(L+1))`. Both imply the weaker bounds using
`e_L=1/(H_L(L+1)^2)` adopted in the manuscript.

They give `alpha_min>=e_L`, `alpha_max<=e_L^(-1)` and
`sum c_l<=e_L^(-3/2)`. Differentiation of `q_0=x sqrt(S_L)` gives the
three displayed derivative estimates. Substitution into
`sup |x|^j exp(-a x^2/4)<=(2j/a)^(j/2)` yields bounds no greater than
`2e_L^(-2)`, `3e_L^(-3)`, and `16e_L^(-5)` respectively. Thus the
single integer `M_L=16e_L^(-5)` works, and

    log_2 M_L = 30L + 4 + 10 log_2(L+1).

In particular the scaling does not introduce an exponential bit-length
cost. The positive square root is real analytic because its argument is
strictly positive on the entire real line.

## Paired odd blocks and all joint moments

In the permanent expansion, `e_j=1+|sigma^(-1)(j)|` is positive and
`sum e_j=2n`. Hence the number of odd e_j is even. An odd e_j makes
all d coordinates in that block odd. To survive Gaussian integration,
a multiplying monomial must have an odd exponent in every one of those
coordinates, spending at least d degrees. Nonpermutation terms with
odd blocks therefore need at least two such blocks and at least
`2d=4L` total degrees.

If there are no odd blocks, every e_j is at least two and their sum
is `2n`, so all e_j are two and sigma is a permutation. This proves
the full joint-moment claim, not just its coordinatewise version. For
the designated degree-`4L` coordinate monomial, every coordinate
exponent remains even, so no odd block can survive; the same permanent
filter therefore supplies the stated first unmatched coordinate moment.

The proof correctly stops below total degree `4L`: at that degree a
monomial distributed across two entire blocks can begin rescuing
nonpermutation terms. No unjustified claim about all moments at that
degree is made.

## Potential, curvature, and normalization

The row and block factors are bounded by one, with gradient norm at
most `sqrt(d)` and Hessian operator norm at most d. Applying the
product rule to `m=2n` factors yields the asserted `m sqrt(d)` and
`m^2 d` bounds. The Hessian correction satisfies

    ||Hess log(1+delta H_A)|| <= delta m^2 d/(1-delta)^2 < eta/2.

The manuscript states the weaker, valid eta sandwich. The multiplier
is everywhere positive; global evenness gives stationarity at zero,
and strict convexity gives its uniqueness as minimizer. Both the
pointwise density-ratio and total-variation constants are conservative
and valid. Integrability and existence of all moments follow directly
from the bounded positive multiplier of the Gaussian density.

The elementary `L=1` specialization also checks: for
`q(t)=t exp(-t^2/2)`, its weighted zeroth and second moments are
`3^(-3/2)`, while the weighted fourth moment is `(5/3)3^(-3/2)`.
Two coordinates per block make the normalizer coefficient rational:
`(27n)^(-n)`. This yields exactly `T_A=5/9+4/(9Z_A)`.

## Complexity and precision

- The potential description uses `O(n^2+nL^2)` operations, and the
  algebraic node/weight descriptions have polynomial length. The
  computed observables are rational for rational A, even though the
  general feature constants may be algebraic.
- On 0–1 matrices, `1<=Z_A<=5/4`. Error at most `lambda/4` in Z
  gives permanent error at most `1/4`.
- For `w=T_A-1+rho_L`, one has `w>=4rho_L/5`. The stated tolerance
  `rho_L lambda/16` keeps its approximation at least `3rho_L/4`.
  Therefore inverse error in Z is at most twice the T error divided
  by rho_L, giving permanent error at most `1/8`. Rounding is valid.
- The precision requirement follows from
  `log(1/lambda)=O(nL^2+n log n+log(1/eta))` and
  `log(1/rho_L)=O(L)`. This is a fine-precision hardness result;
  the manuscript correctly avoids claiming a fixed-accuracy sampling
  lower bound.
- The constant-size inverse map from either observable to the
  permanent is valid throughout the stated open cube. Rational
  division elimination by truncated power series about a point where
  all intermediate denominators are nonzero has polynomial overhead
  `O(n^2(s+n^2))`. Since the polynomial degree is n, truncating at n
  and evaluating at t=1 recovers the permanent exactly. Such overhead
  preserves the imported superpolynomial exponent. The affine map
  from Z to the permanent also preserves the corresponding
  division-free border lower bound.

## Curvature rigidity

Both directions are sound under the theorem's explicit
integration-by-parts assumptions. If
`h=U-||x||^2/2` is convex, then
`g(x)=x dot (grad h(x)-grad h(0))>=0`; centering, isotropy, and
integration by parts give `E g=0`. Since the density is everywhere
positive and g is continuous, g vanishes everywhere. Integrating along
each ray proves h affine, and centering removes its linear term.
The concave case follows by reversing the sign.

The resulting necessity is directional: a non-Gaussian member has
some Hessian eigenvalue below one at some point and some Hessian
eigenvalue above one at some point. It need not have an entire Hessian
matrix strictly below or strictly above the identity in Loewner order.

## Verification limits

This audit independently checks the symbolic arguments and constants.
It does not independently establish the imported circuit lower bound,
claim worldwide novelty, or turn finite computational checks into a
formal proof of the general theorem.
