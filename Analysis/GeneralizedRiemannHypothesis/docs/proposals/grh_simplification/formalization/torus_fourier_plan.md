# Direct torus Fourier reconstruction of the orbital Laurent polynomial

## Scope, status, and source baseline

Commit `065d677592940df3a48762d427d3efa6bd3acdef`; main source `src/Lib/DiscreteSeries/Character/MultiplicityOrbitalIntegral.lean` (903 physical lines). This proposal changes the reconstruction of the regularized orbital integral, while preserving exactly the public predicate `IsOrbitalLaurent` and theorem `exists_laurent_orbital_integral`. It leaves the K-multiplicity theorem, analytic decay, the later open-orbit comparison, and exact formal-degree normalization intact. It therefore does not depend on any unproved radial-Casimir shortcut.

The mathematical proof below is complete, conditional only on the already present source theorems named below. A Lean replacement has not been elaborated or compiled. The gross deletion region is measurable; net savings remain an estimate until a port.

## Notation and already proved inputs

Let K=U(p)×U(q), T its diagonal torus, W the permutations preserving the signs ε, and w=|W|>0. Normalize Haar measures of K and T to mass one. Let l=2λ be the source parameter, δ=l.lowerCount Eq, Δ=l.rootProd Eq, and A_γ=alternant ε γ. Let Λ=l.lowestKType. Set

    D = ((-l).rootProd Ne)^(4n²+1),   a=Λ+δ.

For each K-dominant ν, χ_ν is the source `kTypeChar`. Existing inputs are:

* `WeylCharacterFormula.weyl_character_kTypeChar`: χ_ν|T is Laurent and Δχ_ν=A_(ν+δ).
* `weyl_denominator`: Δ=A_δ.
* `alternant_coeff_of_isKDominant`: [z^(μ+δ)]A_(ν+δ)=1 if μ=ν and 0 otherwise.
* `exists_sign_isKDominant`: choose s_γ∈Z, ν_γ K-dominant with A_γ=s_γ A_(ν_γ+δ). Equivalently it straightens every W-antisymmetric coefficient function. Existing `IsStraightening.coeff_alternant` and `.apply_add_lowerCount` may be retained.
* `MultiplicityOrbitalIntegral.integral_conj_kTypeChar`: ∫K overline(χ_ν)=1 if ν=0 and 0 otherwise. **No character orthogonality is needed as an input.**
* `denseRange_torusEval`, `exists_conj_diagTorusK`, and `mem_closure_of_conj_eq`: Laurent polynomials are uniformly dense on T; every k∈K is conjugate to a torus point; Weyl-averaged Laurent lifts approximate central functions uniformly.
* `exists_kType_multiplicity`: for f_g(k)=c_λ(g^(-1)kg), each character coefficient is integrable over G, and

      d_λ ∫G ∫K f_g(k) overline(χ_ν(k)) dk dg = m_ν∈N,

  with m_Λ=1 and m_ν≠0 ⇒ ν−Λ∈C_l.
* `integrable_mul_dsCoeff_conj`: if the continuous central function d on K has restriction D, g↦d f_g is Bochner-integrable in C(K).

## Lemma 1: an explicit lift of a Weyl average

For a Laurent polynomial p define

    C_p(k) = (1/w) Σ_γ [z^γ](Δp) s_γ χ_(ν_γ)(k).

This is a finite sum. Then

    C_p(diag(t)) = (1/w) Σ_(u∈W) p(t∘u).

Indeed, multiply the left side by Δ and use the straightened Weyl character formula:

    Δ C_p|T = (1/w) Σ_γ [z^γ](Δp) A_γ
             = (1/w) Alt(Δp)
             = Δ (1/w) Σ_(u∈W) p∘u.

Every χ in the finite sum already has a Laurent representative, so this is a Laurent-polynomial identity. Cancel the nonzero Δ in the Laurent domain; no division at singular torus points and no density of the regular torus are needed. Both sides are central on K after lifting by the displayed sum. In particular, if p is W-invariant, C_p|T=p. This supplies the extension d=C_D needed by the **unchanged** analytic integrability lemma.

Lean implementation should make this one finite-sum lemma, retaining `exists_alternant_eq_rootProd_mul` if convenient. There is no need to define a global `IsWeylFamily X Y`, develop its abstract linear-combination API, or prove an orthonormal family of virtual characters. The arbitrary choice of s,ν can be kept in `IsStraightening`, whose two small coefficient lemmas remain useful at the endpoint.

## Lemma 2: compact Weyl integration, proved from present inputs

For every continuous central h on K,

    ∫K h(k) dk = (1/w) ∫T h(diag(t)) |Δ(t)|² dt.            (W)

To prove (W), view both sides as bounded linear functionals on C(K). It suffices to compare them on the span of the χ_ν, since Lemma 1 plus `mem_closure_of_conj_eq` proves this span uniformly dense in central functions.

The left side on χ_ν is δ_(ν,0). The right side is

    (1/w) ∫T A_(ν+δ)(t) overline(A_δ(t)) dt.

Torus monomials are orthonormal. Expanding A_δ and using antisymmetry, each of its w terms contributes the same coefficient [z^δ]A_(ν+δ), which equals δ_(ν,0) by `alternant_coeff_of_isKDominant`. Thus the right side is also δ_(ν,0).

This establishes Weyl integration algebraically from the source's already proved Weyl character formula and a single trivial-character integral. It introduces no differential-geometric Jacobian calculation, no general compact-group representation theory, and no circular reliance on the character orthogonality that the replaced section currently derives via Brauer's rule.

## Lemma 3: the denominator-weighted Fourier identity

For f∈C(K), let

    A f(t) = ∫K f(k diag(t) k^(-1)) dk.

For a function F on T, write Fhat(γ)=∫T F(t) overline(t^γ)dt. Then

    (Δ A f)hat(γ) = s_γ ∫K f(k) overline(χ_(ν_γ)(k)) dk.   (F)

Proof. A f is W-invariant and Δ is W-antisymmetric. Averaging the monomial t^γ over W gives

    (Δ A f)hat(γ)
      = (1/w) ∫T Δ(t) A f(t) overline(A_γ(t)) dt
      = (s_γ/w) ∫T A f(t) overline(χ_(ν_γ)(t)) |Δ(t)|² dt.

Apply (W) to the central function k↦∫K f(yky^(-1))dy times overline(χ_(ν_γ)(k)). Compact Fubini and conjugation invariance of Haar measure remove the central average, proving (F). All integrals here are of continuous functions on compact spaces.

If d is central and d|T=D, then A(df)=D·Af. Ordinary multiplication of Fourier coefficients by a **finite** Laurent polynomial therefore gives

    (Δ A(df))hat(γ)
       = Σ_β D_β (Δ A f)hat(γ−β)
       = Σ_β D_β s_(γ−β) ∫K f overline(χ_(ν_(γ−β))).     (FD)

The last display is the exact convolution needed downstream. It is derived from one elementary torus coefficient identity instead of a separate virtual-character Brauer rule.

## Reconstruction and exact preservation of the source contract

Let d=C_D from Lemma 1 and define

    h = d_λ ∫G d f_g dg ∈ C(K),    F(t)=Δ(t) h(diag(t)).

Existing `integrable_mul_dsCoeff_conj` proves the Bochner integral exists. Existing `integral_mul_dsCoeff_apply_conj` proves that h is central and

    h(diag(t)) = D(t) d_λ ∫G c_λ(g^(-1)diag(t)g)dg,

including at singular t under the same totalized integral convention used by the source. No raw, unregularized integral has been interchanged across G and T.

Apply (FD) inside the Bochner integral. The Fourier coefficient functional and central averaging are bounded linear maps on C(K), so they pass through that integral. The individual compact character coefficient integrals on the right of (FD) are integrable over G by `exists_kType_multiplicity`, so their finite sum can also be integrated termwise. Put

    t(γ)=s_γ m_(ν_γ).

Then exactly

    Fhat(γ) = Σ_β D_β t(γ−β).                              (C)

Since D has integer coefficients (`exists_int_rootProd_pow`) and s,m are integers, every Fhat(γ) is an integer. Apply the existing nine-line `finite_support_inner_of_int` to Mathlib's orthonormal torus monomials. This proves only finitely many Fhat(γ) are nonzero.

Set P=Σ_γ Fhat(γ)z^γ over this finite support. Fourier uniqueness gives P(t)=F(t): all coefficients of their difference vanish, and torus monomials have dense span (`UnitAddTorus.span_mFourier_closure_eq_top`, already used by `denseRange_torusEval`). Equivalently use L² uniqueness and continuity/full support of Haar. There is no new character-completeness theorem.

Now check every field of the existing `IsOrbitalLaurent`:

1. **Torus evaluation.** P(t)=Δ(t)D(t)d_λ∫G c_λ(g^(-1)diag(t)g)dg by definition.
2. **Antisymmetry.** h is central, so h|T is W-invariant. Since Δ is antisymmetric, F is antisymmetric. Fourier coefficient substitution gives `IsWeylAntisymm ε P.coeff`.
3. **Convolution.** Equation (C) is literally the first clause of `IsConeSeriesMultiple`, with exactly the source sign and index convention −β+γ.
4. **Top coefficient.** At a=Λ+δ, straightening gives s_a=1 and ν_a=Λ; the multiplicity theorem gives m_Λ=1. Thus t(a)=1.
5. **Cone support.** If t(γ)≠0, then m_(ν_γ)≠0, hence ν_γ−Λ∈C_l. The retained straightening coefficient lemma gives [z^γ]A_(ν_γ+δ)=s_γ≠0. Taking μ=ν_γ+δ gives μ−a=ν_γ−Λ∈C_l, exactly as required.

No convergent formal power series, division by D, or cancellation on bilateral coefficient sequences is used. This is why this route does not inherit the support gap of the discarded radial-Casimir proposal.

## Lean dependency frontier and proposed organization

Retain MultiplicityOrbitalIntegral lines 1–302 (actual multiplicities), 329–417 (predicate and analytic estimate), 420–481 (integer-coefficient support lemma, centrality, single-exponent Weyl lift, approximation), 644–650 and 663–674 (straightening data and its two coefficient facts), 729–740 (evaluation of the Bochner integral), 778–793 (integer D and endpoint predicate).

Replace the abstract `IsWeylFamily` machinery at 482–640, the virtual-character definition and the orthogonality/span methods at 650–656 and 676–724, the old integral-convolution helper at 743–775, and the reconstruction at 795–901. These five ranges total **355 physical source lines**; this figure includes documentation and whitespace, and is a gross replacement budget, not net savings. Keep the public final theorem name and statement.

Suggested new lemma layer:

* `classFun_of_weylAverage`: Lemma 1; also provides the extension d.
* `integral_classFun_eq_torus`: Lemma 2.
* `fourier_rootProd_centralAverage`: Lemma 3.
* `fourier_rootProd_mul_laurent`: finite convolution (FD).
* `exists_laurent_of_integer_fourier`: generic torus reconstruction, using existing Bessel lemma and Mathlib Fourier completeness.
* reimplemented `exists_laurent_orbital_integral`: reconstruction and the five endpoint checks.

`FormalDegree.integrable_dsCoeff_conj` currently constructs an entire Weyl family solely to extend D. Replace that small setup by `classFun_of_weylAverage` with D invariant; retain the remainder of its integrability proof. All later FormalDegree arguments then consume the unchanged `IsOrbitalLaurent` theorem. A repository text search found the removed family/virtual-character APIs confined to this section, apart from that small FormalDegree setup; this makes the interface migration local.

A plausible first implementation is 200–300 new physical lines, yielding approximately 55–155 fewer physical lines in this local route. This is a planning estimate only; type-class and finite-sum bookkeeping can change it. The defensible substantive simplification is deletion of a custom compact-character completeness/orthogonality layer in favor of the existing Fourier library, with one reusable Weyl integration interface. Do not advertise a proved whole-project percentage reduction.

## Optional implementation variant

One may instead define the regularized G-family directly in C(T), after compact central averaging, and repeat the existing bound with k already diagonal. This removes even the class-function extension of D. The norm estimate is unchanged because multiplying g on the left by k∈K preserves its operator norm. However, retaining the existing C(K) integrability theorem is probably the shorter first port. Both mathematical routes give the same coefficients and endpoint contract.

## Novelty and limitations

The proposal audit found no Weyl-denominator torus-Fourier reconstruction, `IsWeylFamily`, Laurent, or formal-degree-identification proposal in the inspected current/historical corpus. The closest historical one-vector Schur calibration concerns theta-pairing scalar normalization and does not reconstruct central functions on K. The newest coherent-kernel proposal concerns real Weil matrix coefficients and finite-degree truncation, not this compact-character argument.

The mechanism is classical harmonic analysis; the new contribution here is its exact source-specific application and migration boundary. The original proof's K-multiplicity input and open-orbit/formal-degree calibration remain substantive and are not rendered unnecessary.
