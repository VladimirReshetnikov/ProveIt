# Adversarial review: direct neighbour lattice and an isometric section

Pinned source: `065d677592940df3a48762d427d3efa6bd3acdef`.

## Verdict

The affine-section replacement is mathematically sound and substantially stronger than merely replacing the generic reduced-lattice vacuum lemma. It removes the need to construct a unitary generator of the neighbour lattice on the evaluation call path. The key theorem only needs a compact open self-dual integral-module lattice M and an isometric section C=i+k c mapping M into the ambient standard lattice L.

An important economy: the main consumer does **not** need to prove M=zeroTermLattice, or even introduce zeroTermLattice. The vacuum image is M-fixed directly, and M-self-duality controls the translated output. The original zero-term map, its real adapted point, nonvanishing, finite-part preservation, and Heisenberg intertwining are retained. There is no normalized averaging over the noncompact isotropic space I.

## 1. Exact affine-section theorem

Use the source's finite coordinates, so the ambient and reduced Hermitian forms are standard. Let k be the isotropic frame and i the isometric embedding of the reduced space. Thus

    i* i=1,  k* i=0,  i* k=0,  k* k=0.

For any matrix c put C=i+k c. Then

    C* C=1,  C* i=1,  C* k=0.

Let L be the ambient standard lattice. Suppose M is a self-dual lattice in the reduced space, stable under Ô, and C(M)⊂L. Let Z be the existing `zeroTermFin`, e the ambient vacuum, and v0=Z(e).

### Fixed-vector consequence

For m∈M, C m=i m+k(c m) lies in L. The ambient vacuum is fixed by T(Cm), while the source intertwining law gives

    T0(m) v0 = Z(T(Cm)e)=Z(e)=v0.

No characterization of all of the reduced lattice is required.

### Duality consequence

For l∈L and m∈M,

    ψ0(m* C* l)=ψ0((Cm)* l)=1.

Self-duality of M therefore gives C*L⊂M.

### Translated output

If Z(T(y)e)≠0, the existing general support lemma supplies

    y=i w+k b+l,   l∈L.

The already proved Heisenberg composition/intertwining laws yield a root of unity ζ with

    Z(T(y)e)=ζ T0(w)v0.

But C*y=w+C*l and C*l∈M. Since v0 is M-fixed, the exact projective composition law changes T0(w)v0 to a root of unity times T0(C*y)v0. Hence, for every y,

    Z(T(y)e)=ζ_y T0(C*y)v0,
    where ζ_y=0 or ζ_y is a root of unity.                 (A)

This is precisely the source endpoint `exists_zeroTermFin_finHeisenbergOp_eq_smul`, with g B* replaced by C*. The original proof uses B=i g+k c_old; taking C=B g^(-1) shows the conceptual relation, but the new theorem constructs C directly and does not need g.

The phase is not discarded. The scalar in the final translation step is a value of `selfDualAddChar E (star traceOneAdele * star m dot w)`, exactly as in the source. All such values have finite order. The source's multiplier and cocycle theorems remain untouched.

## 2. The actual local neighbour lattice

Write e=`lastSource`, t=`lastTarget`, η=`normNegOne`, so η·barη=−1. The current matrix is γ=1+Aρρ*. Its local action gives the following exact lattice, independently of its matrix presentation.

At a selected place in P:

    M_P = {x∈O^r : x_e+η x_t∈π O}.

At a conjugate place in bar P:

    M_barP = O^r + barπ^(-1) O (e+barη t)
           = O^r + barπ^(-1) O (η e−t).

Away from P∪bar P:

    M_away = diag(κ) O^r.

For the Hom space, impose these conditions separately on every column indexed by X'⊕Unit. This is the same lattice currently named `neighbourLattice`, not an approximation or a larger lattice.

### Check against the current rank-one matrix

At P, γ acts by

    (v_e,v_t) ↦ (π v_e+(π−1)η v_t, v_t).

Then x_e+ηx_t=π(v_e+ηv_t), and conversely this congruence solves for integral v_e,v_t. At bar P it acts by

    (v_e,v_t) ↦ (barπ^(-1)v_e,
                 v_t+(barπ^(-1)−1)barη v_e),

whose image is exactly the displayed enlarged lattice. At other places γ=1. The factors κ are 1 above N, so they do not change these two selected local descriptions.

### Direct self-duality

The two selected lattices are dual. For x_e=πa−ηb and x_t=b, the Hermitian pairing with y at the conjugate place is

    barπ·bar a·y_e + bar b·(y_t−barη y_e).

Thus the dual conditions are barπ y_e∈O and y_t−barηy_e∈O, exactly M_barP. The remaining coordinates are standard and self-dual. Away from N, κ barκ=1, so diagκ O^r is self-dual. This argument uses the source's already normalized self-dual character and does not assume a different local Haar or additive character.

Compactness and openness can be proved directly from these finite linear congruence conditions. A useful global bound is M⊂barπ^(-1)diagκ L0; the right side is compact. M is closed as an intersection of inverse images of O under continuous linear maps, and open by the same description (or by exhibiting an open sublattice). It is Ô-stable.

## 3. A simple section and the `IsNeighbourVector` conditions

Let j_N be the idempotent of P∪bar P. For an actual neighbour vector x∈M define

    σ(x)=j_N π^(-1) x_e.

To feed the source's `LiftsNeighbours`, use x0=diag(barκ)x; κ barκ=1 and κ=1 above N. Therefore σ(x0)=σ(x). The pair (σ(x),x0) satisfies every field of `IsNeighbourVector π δ`:

* δσ=σ because δ=1 above N and σ is supported there.
* Entries other than e,t are integral.
* barπ x0 is integral everywhere.
* At P and bar P, σ−π^(-1)(x0)_e=0. Away from them, σ=0, π is a unit, and x0 is integral.
* At P,

      barησ−π^(-1)(x0)_t
        = barη π^(-1)((x0)_e+η(x0)_t)∈O.

  At bar P, (x0)_t−barη(x0)_e∈O and π is a unit. Away from N the assertion is again integrality of x0.

The source's `liftVector` introduces the factors `flipScale E` and u in the isotropic-plane coordinate; these must be included in c. The whole section should retain the existing `gradeZeroRows` Kronecker factor. In those coordinates, the section is exactly C=i+k c, with c supported above N, and `LiftsNeighbours` plus integral `gradeZeroRows` proves C(M)⊂L. This is an explicit algebraic section, not a selection of unrelated lifts for each x.

## 4. The two extra identities required by the real consumer

The input to `finEval` is translated first by τ=`stackedStringMapFin`. The source needs:

    C*τ=0,        C*y=i*y when y vanishes above N.

The first follows from the same grade-zero-row argument as current `conjTranspose_latticeLift_mulVec_stackedStringMapFin`: the string map is zero on the grade-zero source columns. Its proof does not use the old neighbour matrix; abstract it to any first Kronecker factor.

The second is immediate from C*=i*+c*k*: because c is supported above N, c*k*y=0 for y vanishing there. Therefore (A) at τ+y gives exactly the current `exists_finEval_finHeisenbergOp_vacElem` conclusion, with output translation i*y and the same zero-or-root-of-unity scalar.

## 5. Denominator bounds remain, but the old unitary generator is unnecessary

Let e_away=1−j_N. Define

    A_away=e_away i diagκ

in the appropriate Kronecker column coordinates. `LiftsNeighbours` applied to c=0 and x=e_away times an integral basis vector proves A_away is integral. Indeed all the IsNeighbourVector congruences are automatic away from N.

For y vanishing above N,

    i*y=diagκ A_away* y,

because κ barκ=1. The same `MatchesDenominators` hypothesis now controls support of the entries of A_away directly through `zeroPart.incl`. Apply the existing `conjTranspose_mulVec_mem_weightedTranslations` lemma. This replaces the current chain through integral `latticeLift`, `latticeUnitary_mulVec_conjTranspose_latticeLift_mulVec`, and the cancellation of the unitary factor. It does not remove or weaken the arithmetic denominator condition.

## 6. Compact self-dual fixed line: normalization and cocycle check

Let L0 be the reduced standard lattice, μ the ambient additive Haar measure normalized by μ(L0)=1, and T the exact source Heisenberg operators. Suppose M is compact open, Ô-stable, and self-dual. Its cocycle is trivial on M: the scalar is ψ0(bar c0·y*x), and Ô-stability lets self-duality test the trace-one-scaled vector. Here c0=`traceOneAdele` is integral; there is no division by 2.

For representatives r_a of M/(M∩L0), set v_M=Σ_a T(r_a)e0. Exact cocycle triviality on M makes this independent of representatives and M-fixed. Orthonormality of standard-lattice coset translates gives <e0,v_M>=1, so v_M≠0.

For an M-fixed f in finitePart, put S_M f=∫M T(m)f dμ(m) and let P0 be the normalized L0 average. Existing source identities give P0 f=<e0,f>e0. Compact Fubini and the commutator character imply

    S_M P0 f = μ(M) μ(M∩L0) f.

Indeed, after commuting T(m) past T(l), the m-integral vanishes unless l∈M^perp=M. On the other hand, the existing compact-coset integration lemma gives

    S_M e0=μ(M∩L0) v_M.

Since M∩L0 is open, its measure is positive, and cancellation gives

    μ(M) f=<e0,f>v_M.

Setting f=v_M shows μ(M)=1, and hence f=<e0,f>v_M. Apply this to v0=Z(e), which is finite and nonzero by retained source results. This yields the exact nonzero scalar times the same representative sum needed by `isAdmissibleEval_finEval`. That endpoint already absorbs this scalar c into its global constant C=c·|AwayLatticeQuotient|, so no new normalization theorem for the zero term is needed.

This compact argument is sound. It must not be replaced by an average over the full isotropic adelic subspace I, which is noncompact and is not how `zeroTermFin` is normalized.

## 7. Dependency and savings caution

A repository search found every occurrence of `zeroTermLattice`, `neighbourAxis`, `neighbourScale`, `neighbourMatrix`, `neighbourCoeff`, `neighbourUnitary`, `latticeUnitary`, `latticeLift`, `planeCoeff`, and `isotropicCoeff` in only these files:

* `New/UpperBound/Seesaw/EdgePairEvaluation.lean`;
* `New/UpperBound/Seesaw/NeighbourLattice.lean`;
* `New/UpperBound/Seesaw/AdmissibleEvaluation.lean`.

The general support lemma `exists_sub_orthogonal_of_zeroTermFin_ne_zero` has an external consumer in Frequency and must stay. `exists_eq_smul_omega_vacElem` stays for GaloisLaw. The source's `omega_vacElem_sum`, finite cocycle, finite multiplier, adapted-splitting theorem, and finitePart stability remain needed elsewhere. Thus the new argument removes a **local application branch**, not those global foundational modules.

The original narrow proposal only removed about80 physical lines and risked a net increase. The broader proposal additionally removes the rank-one neighbour construction/column coefficient verification and several unitary-based adapters in AdmissibleEvaluation. These are the real source of potential substantial savings. Exact net savings require implementing the congruence-lattice topology/duality and residue-representative lemmas; those costs cannot be omitted. The away quotient cardinality and coefficient-budget proof stay.

## 8. Low-risk implementation variant with a sparse triangular basis

If preserving the existing unitary APIs is preferable for the first port, the same local lattice is generated on the two distinguished coordinates by

    A_P    = [[π, -η], [0, 1]],
    A_barP = [[barπ^(-1), 0], [barη·barπ^(-1), 1]],
    A_away = I.

The selected blocks are inverse adjoints. With diagκ away from N this gives a sparse adelic unitary generator of the same M. Its column lift coefficient is σ(column)=j_N π^(-1)column_e. This can replace the current rank-one `1+Aρρ*` presentation while retaining the current zeroTermLattice and Weil-vacuum machinery, avoiding the new compact fixed-line infrastructure on the first migration. It is a smaller conceptual change, but offers a concrete fallback if the full lattice-first port does not improve measured code size. No separate saving or novelty claim is counted for this fallback.

## 9. Final manuscript review

A separate automated mathematical review of the final TeX found no substantive error in the direct lattice, duality, section formula, phase direction, compact fixed-line proof, torus reconstruction, or finite-compression appendix. Three clarifications were incorporated:

1. Continuity is used on compact integration domains; global orbit maps are not asserted to have compact support.
2. The Fourier coefficient functional is applied after compact central averaging, using `A h = h|T` and `A(d f_g) = D A(f_g)`.
3. The denominator adapter retains `inv_xFin_flipSum`: inverse framing mixes indices only within a source or target block, where `selfOrConj` is constant.

This is a mathematical review of the proposed argument, not an independently compiled Lean proof or a kernel replay of the upstream development.
