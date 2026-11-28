# Independent audit: a coherent Gaussian kernel for the Fock layer

## Scope and verdict

This audit uses the unchanged checkout of ProveIt at commit
`9728890ff07679e97537b5c8ff90a9c948f867b7`. It checks the proposed coherent
Gaussian kernel against the actual conventions of the Lean files. It is a
mathematical and source-level audit, not a Lean compilation certificate.

**Verdict:** the proposed kernel is correct. It gives the existing harmonic
matrix-coefficient theorem and the existing infinitesimal Weil action, with the
same normalization and signs. The two principal convention hazards are:

1. The positive-coordinate substitution in a normal-order action formula has a
   transpose: it is `(A - B D⁻¹ C)ᵀ z₊`.
2. With holomorphic coherent parameters `E_w = exp(wᵀ ζ) vac`, the coherent
   matrix coefficient is `⟨E_{bar z}, W_g E_w⟩ = K_g(z,w)`. Writing `E_z` in the
   first argument instead changes `z` to `bar z`.

There is no missing analytic obstruction, but scalar pointwise differentiation
must not be silently promoted to differentiation in the repository's L¹ Fock
norm. A safe first implementation retains the existing L¹ differentiability
lemma and uses the new formula only to identify its derivative.

## 1. Exact source conventions

All paths below are relative to
`Analysis/GeneralizedRiemannHypothesis/Lean/grh/src`.

* `Lib/Weil/Fock/Basic.lean`, `holomorphicCoord_eq`: positive coordinates are
  conjugated and negative coordinates are unchanged. Thus
  `ζ(x) = (bar x₊, x₋)`.
* The same file, `realVac`: `e(x) = exp(-x* x / 2)`.
* `Lib/General/Analysis/GaussianIntegral.lean`, `normalizedVolume`: the measure
  is ordinary complex Lebesgue measure divided by `π^n`.
* `Basic.lean`, `realMultiplier` and `principalMinor_sign_eq_det`: the
  multiplier is the conjugate of the negative principal minor, hence
  `Δ(g) = overline(det D)`.
* `Basic.lean`, `realWeil`: the action is

  `W_g f = Δ(g) ∫ f(y) ρ(g y) e dy`.

* `Basic.lean`, `beta_mul_realVac`:

  `ρ(y)e(x) = e(x)e(y) exp(overline(ζ(y))ᵀ ζ(x))`.

* `Basic.lean`, `fockInner`, and
  `Lib/Weil/Construction/HeisenbergModel.lean`, `modelInner`: the inner
  product is conjugate-linear in its first argument.
* `Lib/GLn/SchurModule/Basic.lean`, `linSubst`: `linSubst M P` is the
  polynomial `P(Mᵀ z)`, since it sends `X_j` to `Σ_i M_ij X_i`.

The last point is particularly easy to miss when translating the matrix
formula into Lean.

## 2. Coherent vectors and the kernel

Write

\[
g=\begin{pmatrix}A&B\\C&D\end{pmatrix},\qquad
J=\operatorname{diag}(I_p,-I_q),\qquad g^*Jg=J.
\]

Use holomorphic parameters:

\[
E_w(y)=\exp(w^T\zeta(y))e(y),\qquad w=(w_+,w_-).
\]

Every `E_w` already belongs to the source's Fock space: choose `v` with
`ζ(v)=bar w` and use

\[
E_w=e^{\|w\|_2^2/2}\rho(v)e.
\]

There is no need to define a new Hilbert completion or change the source's
Banach model. Point evaluations are continuous by `valueAt`, and
`modelInner_heisenbergOp_vacElem` gives

\[
\langle E_{\bar z},f\rangle
=f(\zeta(z))/e(\zeta(z)).
\]

Thus the following two descriptions of the kernel agree:

\[
(W_gE_w)(x)=e(x)K_g(\zeta(x),w),\qquad
K_g(z,w)=\langle E_{\bar z},W_gE_w\rangle.
\]

The claimed formula is

\[
K_g(z,w)=\frac1{\det D}\exp\left(
z_+^TBD^{-1}z_-
+z_+^T(A-BD^{-1}C)w_+
+w_-^TD^{-1}z_-
-w_-^TD^{-1}Cw_+\right).
\]

### Independent derivation

The unitary relations give

\[
A^*A-C^*C=I,\quad A^*B=C^*D,\quad D^*D-B^*B=I.
\]

In particular, `D` is invertible, since `D*D = I+B*B`. Set

\[
H=\frac{I+g^*g}{2},\qquad
T=\begin{pmatrix}I&0\\C&D\end{pmatrix}.
\]

Direct block multiplication gives

\[
H=\begin{pmatrix}I+C^*C&C^*D\\D^*C&D^*D\end{pmatrix}
=T^*T,
\qquad \det H=|\det D|^2.
\]

For fixed output parameter `z=ζ(x)`, the action integral, after removing
`e(x)`, is

\[
\Delta(g)\int\exp(-y^*Hy+a^Ty+y^*b)\,d\mu(y),
\]

where

\[
a=\binom{A^Tz_+}{B^Tz_++w_-},\qquad
b=\binom{w_++C^*z_-}{D^*z_-}.
\]

The linear-source Gaussian formula makes this
`Δ(g) det(H)⁻¹ exp(aᵀH⁻¹b)`. Its algebra is especially short because

\[
T^{-*}b=\binom{w_+}{z_-},\qquad
H^{-1}b=\binom{w_+}{D^{-1}z_--D^{-1}Cw_+}.
\]

Expansion gives exactly the four displayed kernel terms; moreover
`Δ(g)/det H = 1/det D`.

### The needed Gaussian lemma can reuse an existing result

`GaussianIntegral.lean`, `integral_gauss`, already proves the accretive-matrix
Gaussian with an antiholomorphic linear source. A general two-source lemma
does not require new diagonalization or a new change-of-variables theorem.

For any accretive `H` and arbitrary `a,b`, put
`s=H⁻ᴴ bar a`. Then `s*H=aᵀ`, and

\[
-y^*Hy+a^Ty+y^*b
=a^TH^{-1}b
-(y-s)^*H\big((y-s)-(H^{-1}b-s)\big).
\]

Translation invariance followed by `integral_gauss` proves the required
formula. This is the same proof pattern already used for `H=I` in
`Basic.lean`, `integral_exp_holomorphicCoord`.

## 3. Finite coefficient extraction and normal ordering

Define

\[
S=A-BD^{-1}C,
\quad R=BD^{-1},
\quad F=D^{-1}C,
\quad \mathcal C_F=\sum_{a\in -,\ b\in +}
F_{ab}\,\partial_{u_{-,a}}\partial_{u_{+,b}}.
\]

For every polynomial `P`, differentiating the coherent parameter at zero gives

\[
\begin{aligned}
(W_gv_P)(x)
={e(x)\over\det D}\,
e^{z_+^TRz_-}
\left[\exp(-\mathcal C_F)P\right]
\left(S^Tz_+,D^{-1}z_-\right),\qquad z=\zeta(x).
\end{aligned}
\]

Here the exponential of the differential operator is the **finite sum**

\[
\exp(-\mathcal C_F)P
=\sum_{k=0}^{\lfloor\deg(P)/2\rfloor}
{(-1)^k\over k!}\mathcal C_F^kP.
\]

This is a locally nilpotent operator on polynomials, so no convergence theorem
is needed for this exponential. The scalar creation factor is generally not a
polynomial; it should not be asserted that a noncompact `g` preserves the
polynomial vectors.

The required substitution is `Sᵀ z₊`, **not** `S z₊`. The identity
`S=(A*)⁻¹` follows by comparing the block inverse of `g` with `Jg*J`.

More generally, for polynomials `Q,P`, with coefficient conjugation denoted by
`bar Q`,

\[
\langle v_Q,W_gv_P\rangle
=\left[\bar Q(\partial_z)P(\partial_w)K_g(z,w)\right]_{z=w=0}.
\]

This formula uses ordinary derivatives. A monomial derivative of order
`α` is `α!` times the corresponding Taylor coefficient. A Lean implementation
using raw coefficient extraction must include these factorials, or consistently
use exponential generating coefficients.

Sanity checks needing no numerics:

* At `g=I`, `K=exp(zᵀw)`.
* For block diagonal compact `g`, `B=C=0`, and the formula is
  `det(D)⁻¹ exp(z₊ᵀAw₊+w₋ᵀD⁻¹z₋)`. This is precisely
  `Δ(g) f(g⁻¹x)` under `ζ=(bar x₊,x₋)`.
* At `z=w=0`, the kernel is `det(D)⁻¹`, agreeing with
  `PolynomialVectors.lean`, `realWeil_vacVector_apply_zero`.

## 4. The existing harmonic theorem is a direct corollary

The relevant theorem is `OscillatorPair.lean`,
`fockMatrixCoeff_eq_fockInner`. Its assumptions are **termwise** harmonicity:

\[
\partial_i\partial_j P=\partial_i\partial_j Q=0
\quad\text{if }d_i=d_j\text{ and }\varepsilon_i\ne\varepsilon_j.
\]

It also assumes `g_ij=0` for `d_i≠d_j`. Consequently `BD⁻¹` and `D⁻¹C`
have nonzero entries only between opposite-sign indices with the same label.
Proving this consequence still requires a small inverse block-support lemma.

The input harmonicity annihilates `𝒞_F P`, so the annihilation exponential
becomes the identity. The output harmonicity makes every nonconstant term of
the creation exponential invisible to the differential pairing with `Q`.
One may truncate the creation exponential at `deg Q`; all higher terms are
irrelevant to that finite derivative. This does not require an infinite formal
power-series framework.

Let

\[
L=\operatorname{diag}(S,D^{-T}),\qquad
C_0=\operatorname{diag}(A,\bar D).
\]

Then the surviving kernel is `det(D)⁻¹ exp(zᵀLw)`, and
`L=C₀⁻ᴴ`, while `C₀` is exactly the source's `complexLinearPart g`.
Thus

\[
\langle v_Q,W_gv_P\rangle
={1\over\det D}\langle v_Q,v_{\operatorname{linSubst}(L)P}\rangle
={1\over\det D}
\langle v_{\operatorname{linSubst}(C_0^{-1})Q},v_P\rangle.
\]

The second equality is already supported by the Fischer substitution-adjoint
API `fockPairing_linSubst` and `map_linSubst` in
`Lib/GLn/SchurModule/Basic.lean`. This recovers the exact existing theorem,
including the side on which the substitution appears.

This argument must not be generalized without proof to arbitrary joint
harmonics killed only by sums of mixed derivatives. Those weaker assumptions
do not annihilate a completely arbitrary contraction matrix `F`. The exact
existing theorem, and `HolomorphicData.lean`'s documentation, explicitly use
the stronger termwise condition, so there is no problem at the current call
sites.

## 5. L¹ analysis: what is justified, and how

The source Fock space is a Banach subspace of L¹, not the Hilbert completion.
The proposed calculation works in that space.

### Coherent vectors and parameter derivatives

`Basic.lean`, `integrable_exp_mul_realVac`, proves the integrability of
`exp(c ‖x‖) |e(x)|` for every real `c`. Every finite coherent derivative is a
polynomial times `exp(wᵀζ(x))e(x)`. On a compact set of `w`, all such
derivatives are dominated by `A exp(c ‖x‖)|e(x)|`; polynomial growth can be
absorbed into a larger exponential linear in `‖x‖`.

This proves finite complex parameter differentiation in L¹. An economical
formalization proves a first-derivative lemma for
`P(ζ(x)) exp(wᵀζ(x))e(x)` and iterates it. Alternatively, use its reproducing
Bochner integral and the existing holomorphic-integral API; the integrand is
holomorphic in `w` and has the preceding uniform majorant.

For fixed `g`, `realWeil g` is already a continuous linear map, hence commutes
with these finite parameter derivatives. This establishes the normal-order
formula in the source Fock space, rather than merely pointwise on functions.

There is an even narrower first port: keep the already defined `polyVector`,
differentiate the **scalar** Gaussian integral in `w` for fixed `g,x`, and
deduce the pointwise polynomial-action formula directly. The same domination
justifies those scalar derivatives. Function extensionality then gives the
action identity. This route needs no new L¹-entire coherent-family API; the
existing L¹ group differentiability lemma is retained separately for the Lie
action theorem. It is the recommended minimal implementation if minimizing
new analytic infrastructure is the priority.

### Gaussian action integral

The action integral is Bochner integrable because

\[
\int\|E_w(y)\rho(gy)e\|_1\,d\mu(y)
=\|e\|_1\|E_w\|_1<\infty.
\]

Here the Heisenberg operators are L¹ isometries. Continuous evaluation
`valueAt` commutes with that Bochner integral. Consequently no undocumented
Fubini swap is needed to reduce the action to the scalar Gaussian integral.

For the scalar Gaussian, `H≥I/2` gives

\[
\left|e^{-y^*Hy+a^Ty+y^*b}\right|
\le e^{-\|y\|_2^2/2+c\|y\|_2}.
\]

Polynomial parameter derivatives have the same type of integrable majorant.

### Direct control of the output

If one wants an independent output estimate, `D*D=I+B*B` gives

\[
I-(BD^{-1})^*(BD^{-1})=D^{-*}D^{-1}>0,
\]

so `κ=‖BD⁻¹‖₂<1` in nonzero dimension. Hence
`|z₊ᵀBD⁻¹z₋|≤κ(‖z₊‖²+‖z₋‖²)/2`, and the output is bounded by a polynomial
times `exp(-(1-κ)‖x‖²/2+c‖x‖)`. This proves integrability, although it is
unnecessary once the formula is identified with the existing bounded action.
The zero-dimensional/empty-sign cases should be handled by the usual empty
matrix conventions rather than by an assertion about a nonempty unit sphere.

## 6. Weil derivative and a safe implementation route

Let `g(t)=I+tY+o(t)` with
`Y = [[α,β],[γ,δ]]`. Differentiating the normal-order expression at the
identity gives

\[
\begin{aligned}
dW(Y)P={}&-\operatorname{tr}(\delta)P
+\sum_{i,j\in+}\alpha_{ij}X_i\partial_jP
+\sum_{i\in+,j\in-}\beta_{ij}X_iX_jP\\
&-\sum_{i\in-,j\in+}\gamma_{ij}\partial_i\partial_jP
-\sum_{i,j\in-}\delta_{ij}X_j\partial_iP.
\end{aligned}
\]

This is exactly `Σ_ij Y_ij raiseOp i (lowerOp j P)`, because
`(-∂_i)X_j = -X_j∂_i-δ_ij` on the negative block. In particular, the
negative trace is accounted for; it is not an extra metaplectic half-trace.

For the first implementation, keep
`PolynomialVectors.lean`, `differentiableAt_realWeil_polyVector`
(the current proof is approximately lines 269–304). It already proves
differentiability in the required L¹ norm. Apply continuous point evaluation
to this derivative and to the explicit normal-order expression, use scalar
derivative uniqueness, and finish by function extensionality. This bypasses
the current identification through dense polynomial pairings, differentiated
raising/lowering relations, commutators, and a sesquilinear uniqueness lemma.

Deleting the existing L¹ differentiability proof is a separate optimization:
the squeezed output has a uniform Gaussian majorant near the identity, but
that dominated differentiation theorem would still need to be formalized.
The first implementation should not depend on this further work.

## 7. Density and dependency accounting: keep the scope narrow

There is also a direct coherent proof of `denseRange_polyVector`, but the
proposal inventory identifies the density improvement as already occupied.
It is therefore **excluded from the recommended new change and its savings**.
For completeness, the mathematical observation is as follows. For fixed
`w`, let

\[
P_N(z)=\sum_{k=0}^N\frac{(w^Tz)^k}{k!}.
\]

Then `P_N(ζ)e→E_w` pointwise and in L¹, by domination with
`2 exp(c‖x‖)|e(x)|`. The coherent vectors are nonzero scalar multiples of
vacuum translates, and `HeisenbergModel.lean`, `hom_ext`, already makes those
translates total. This can replace the current proof through
`WeightedNorms.exists_tendsto_fockMoment`.

That improvement would remove a dependency from the density proof. It does **not** justify
claiming the deletion of `WeightedNorms.lean`, which has substantial independent
downstream uses. Likewise, proving the new kernel does not itself remove the
abstract Heisenberg representation, its cocycle proof, the global theta
construction, or the local correspondence.

Source searches show that the auxiliary harmonic induction and coefficient
recurrences in the first part of `OscillatorPair.lean` are only used there.
The raising/lowering coefficient identities are only used in that first part
and `PolynomialVectors.lean`; they can either be retained as short corollaries
of the kernel or removed after replacing the inner-product and derivative
proofs. Exact net line savings require implementing the new finite-derivative
API and rebuilding its actual dependents.

## 8. Suggested proof order

1. Add the two-source Gaussian lemma as a small corollary of `integral_gauss`.
2. Define coherent vectors by existing vacuum translates; establish the
   normalized coherent pairing and the scalar Gaussian parameter derivative
   lemma. Full L¹-entire dependence on the coherent parameter is optional.
3. Prove the block algebra and coherent action formula.
4. Derive the polynomial normal-order formula by finite derivatives.
5. Derive Fischer inner product, harmonic coefficient identity, and Weil
   derivative, retaining the current L¹ differentiability theorem initially.
6. Retain the existing density proof and the separately proposed density
   improvements; neither is a novel contribution of this proposal.
7. Rebuild downstream callers and only then remove orphaned recurrences.

The principal mathematical checks are complete. Remaining uncertainty is the
size of the Lean implementation and its net reduction after all source
conventions and finite-derivative lemmas are encoded.

## 9. Independent review of the supporting Python checks

I read `output/coherent_kernel_simplification/checks/verify_kernel.py` without
rerunning it. Its principal checks genuinely exercise different algebraic
paths:

* The seven exact examples include nonreal phases, nontrivial positive and
  negative block mixing, a nontrivial label decomposition, and empty positive
  or negative blocks. This is substantially stronger for sign/transpose
  detection than checking only a real scalar hyperbolic rotation.
* The Wick recursion obtains its means and covariance from the original
  Gaussian matrix `H`; it is independent of the finite contraction routine.
  For a first antiholomorphic variable its covariance with a holomorphic
  variable is `H⁻¹[j₂,j]`; in the opposite order it is `H⁻¹[j,j₂]`. Both index
  conventions in the code are correct.
* `jet=1+quad` is sufficient for harmonic probes of total degree at most three:
  every omitted creation term has total degree at least four. The substitutions
  use the required transposes, and the complex scalar multiples in the probe
  polynomials help test conjugate-linearity of the first argument.
* The Hermite quadrature uses `y=T⁻¹u`, the Jacobian `|det T|⁻²`, the normalized
  factor `π⁻²`, and the original translated-vacuum cross term. The extracted
  Gaussian is exactly `exp(-u*u)` because `H=T*T`. I found no normalization or
  conjugation error in that computation.

Two limitations were reported to the parent for tightening or explicit
documentation:

1. The Lie test manually supplies the polynomial linearization `phi` and checks
   its coefficient extraction against `raise_a lower_b`. It does not ask SymPy
   to differentiate the full matrix kernel independently. Its matrix-unit
   basis is a basis of the **complexified Lie algebra**; arbitrary matrix units
   are not velocities of curves in `U(p,q)`.
2. In the reviewed version, `negative_control` assigns the two formulas
   `(1-h²)/c³` and `1/c³` directly and checks that they differ. This is a correct
   mathematical counterexample, but it is not a regression test of the
   implementation. A stronger negative control computes the first value with
   `normal_contract`, the creation jet, and `pairing`, and the second with the
   harmonic-only substitution formula. The actual value for `c=5/3,h=4/3` is
   `-21/125`; the invalid harmonic shortcut gives `27/125`.

The parent reported passing counts of 35 block identities, 130 Gaussian
moments, 986 harmonic coefficients, and 1120 generator cases. This audit checks
the design and mathematics of those tests; it does not independently certify
their execution, nor convert finite tests into a proof.


## Post-review remediation by the report author

The two diagnostic issues noted in the initial script review were addressed before the delivered run. The generator linearization is now computed by symbolic differentiation of the full block-kernel exponent and determinant at `I+t E_ab`, rather than manually encoding its four cases. These are curves in the complexified matrix space, not generally curves in U(p,q). The negative control is now calculated through `normal_contract`, the output creation jet and `pairing`; it asserts the resulting value is -21/125 and compares it with the incorrectly simplified 27/125. The final `checks/verification.json` records the rerun.
