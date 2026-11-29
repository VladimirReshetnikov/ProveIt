# Analytic audit of the compact Rallis migration

Readable source pin: `cb598e155abe988e665222b7865f30f2c10bebef`.
Compact source: `lsernau/grh-lean`, directory `grh-compact`, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`.

This is an independently reviewed mathematical route already present in the
upstream compact source. It is a migration recommendation, not a claim that
the reviewer invented the argument or verified its entire Lean dependency
graph.

## 1. The readable source already has the required mixed inner-product formula

`Lib/SiegelWeil/RallisInner/Doubling.lean:524`,
`New.SiegelWeil.inner_product_formula`, takes:

* a clean original datum f;
* an **arbitrary** second datum f';
* rapidly decreasing automorphic functions y,y';
* the stable-range condition m>2n.

It asserts both absolute integrability and

    <Theta_(f') y', Theta_f y>
      = vol([U(T)]) integral_G <f', omega(g) f> <y', R(g)y> dg.

Only f must be clean. The second datum need not be sharp, clean, or uniformly
bounded in norm. Thus the compact local-dual-datum theorem can use this
existing mixed formula directly; there is no need to replace doubling.

## 2. The new local input and the vanishing argument

For a finite set A of finite places at which f is vacuum, the compact source
constructs f'_A with the exact mixed-coefficient identity

    <f'_A, omega(g)f> = 1_(C_A)(g) <f,omega(g)f>,

where C_A consists of the adelic group elements integral at A. This is
`exists_dual_datum` in compact
`Lib/SiegelWeil/RallisInner/SharpData.lean:245`. Its construction uses an
integral isotropic frame available in the stable range, a target-group
unipotent, and a finite Heisenberg translate. The source has not merely
renamed the Rallis-series inverse.

Assume Theta_f y=0. For every rapidly decreasing y', the mixed inner-product
formula with f'=f'_A gives

    integral_(C_A) Phi_(y')(g) dg = 0,
    Phi_(y')(g)=<f,omega(g)f><y',R(g)y>.

Let A run through R minus S0, where R ranges over finite sets of places and
S0 is the finite support of the nonvacuum data. Then C_A decreases to
C_(S0-complement). The formula with f'=f already tells us that Phi_(y') is
integrable. Antitone continuity of the set integral therefore gives

    integral_(C_(S0-complement)) Phi_(y') = 0.

**No uniform bound on the norms of f'_A is needed.** Every mixed integrand is
the indicator of a measurable set times the *same* integrable diagonal
integrand. This fixed domination is the crucial analytical reason the local
cutoff argument avoids the universal vacuum-tail estimate.

Sharpness evaluates the last integral as

    c integral_(G_infinity) kappa(x) <y', R(x)y> dx,
    kappa(x)=<v,Omega(x)v>,   c != 0.

Consequently this real integral vanishes for every rapidly decreasing y'.
This is compact `integral_eq_zero_of_lift_eq_zero`, followed by
`realConv_eq_zero_of_lift_eq_zero`, in
`Lib/Weil/CompactLift/RallisFormula.lean`.

## 3. Why the real-convolution conclusion is valid

Suppose kappa is integrable, as in the public readable convolution theorem,
and put z=C_kappa y. Since y is bounded and the automorphic quotient has
finite volume, z is bounded and square-integrable; the existing convolution
lemma supplies automorphy/continuity.

One must **not** simply take y'=z in the previous identity: an integrable
convolution need not preserve rapid decrease. Instead use translates of y.
Every R(x)y is rapidly decreasing. The preceding vanishing therefore gives

    <R(x)y,z>=0 for every real x.

Conjugation and Fubini then give

    <z,z> = integral kappa(x)<z,R(x)y> dx = 0.

All interchanges are dominated by the L1 norm of kappa, bounds for y,z, and
the finite quotient volume. Positivity gives z=0 (as an L2 vector, and
pointwise for its continuous representative).

If v is an edge vector for the fixed source type, the existing type-scalar
formula makes the real integral with y'=y equal to

    Z_v ||y||^2,   Z_v != 0.

Thus injectivity of the lift follows directly. It does not pass through the
global operator `rallisSeries` or a near-identity estimate for that operator.

## 4. Retain the exact norm identity as a convergent scalar series

The readable mixed formula for f'=f supplies one absolutely integrable
adelic kernel. Partition the finite adelic group into the relevant integral
cosets, using representatives u. On each coset, the vacuum factor and
sharpness give

    integral_coset Phi_(y')
      = c vacuumCoeff(u)
          integral_real kappa(x)<y',R(xu)y> dx.

For forms of the fixed source type, finite translation preserves that type,
so the real integral is

    Z_v <y',R(u)y>.

Countable decomposition of an absolutely integrable function now yields

    HasSum_u [vol([U(T)]) c Z_v
                vacuumCoeff(u)<y',R(u)y>]
             <Theta_f y',Theta_f y>.

This is the compact `rallis_inner_product_euler`. Its constant is the same
explicit volume times local mass times real scalar already used by the
readable argument; no unspecified inequality replaces the calibration.

The summability statement is for the actual scalar pairings. It does not
require separately proving that sum_u |vacuumCoeff(u)| converges uniformly
for every bounded function. This distinction permits retirement of the
general bounded-function Rallis-series construction while preserving the
norm consumer.

## 5. A common Hecke element without a function-valued series

Compact `New/Exchange/CharacterLiftNorm.lean:113` exports the exact scalar
HasSum norm identity. Compact
`New/Trace/GoodFormTransfer.lean:27`, `exists_common_hecke_rallis`, consumes
these scalar identities simultaneously on two spaces.

Let H be the algebraic Hecke algebra, V,V' the finite-dimensional spaces of
forms, and rho,rho' its actions. Send h in H to the pair of weighted Gram
forms

    Phi(h)=(a <.,rho(h).>, a' <.,rho'(h).>).

Choose bases if desired, so the codomain is a finite-dimensional space of
matrix coefficients. The image is a finite-dimensional linear subspace and
therefore closed. Each paired coset contribution is Phi(h_u) for the **same**
finite Hecke average h_u on both spaces. The two scalar HasSum identities
give a limit (B,B') of these paired images. Closedness implies

    (B,B')=Phi(h) for some single h in H.

There is no asserted sum of the h_u in H, no topology on H, and no need to
choose unrelated endomorphisms on the two spaces before comparing them. The
compact implementation embeds its finite-dimensional image into the
Hausdorff product space of all matrix-coefficient functions; using chosen
bases gives the equivalent normed finite-dimensional formulation.

`review_analytic/CommonImageLimit.lean` checks precisely the latter abstract
closed-image mechanism, including weighted simultaneous limits and without
topology, dimension, or summability hypotheses on H. It does not check the
theta identities that supply the HasSum inputs.

## 6. What this review supports and what remains

The review confirms a genuine alternative proof route, not a comparison of
physical line counts alone:

    mixed inner product + exact finite-place dual datum
      -> cut integrals vanish
      -> fixed-integrand dominated limit
      -> real convolution vanishes / edge lift injective;

    absolute mixed integral
      -> exact scalar coset HasSum
      -> paired finite-dimensional closed image
      -> one common Hecke element.

The local dual-datum construction and all its interfaces must still be
ported and checked against the readable definitions. The accompanying consumer audit identifies the remaining uses of universal
vacuum-coefficient summability and function-valued Rallis-series results;
all must migrate before deletion of whole files. The scalar norm argument and the simultaneous Hecke image
route above provide concrete replacements for the two principal consumers,
but do not themselves certify all imports or foundational dependencies.
