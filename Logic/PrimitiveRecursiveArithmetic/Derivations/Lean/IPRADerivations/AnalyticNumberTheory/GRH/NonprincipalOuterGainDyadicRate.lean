import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalOuterGainDrop

/-!
# Dyadic decay of the literal outer harmonic mesh product

A doubling of the positive row index contributes one complete dyadic
mesh block. Iterating the checked loss for that block gives a uniform
dyadic bound at every later row number and every positive mesh.
-/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterGainDyadicRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded)
open NonprincipalOuterExponentialTelescope (gainNumerator gainDenominator strideProduct stride_zero)
open NonprincipalOuterGainBlocks (stride_split block_gain_bound dyadic_block_gain)
open NonprincipalOuterGainDrop (numerator denominator value denominator_positive)
open NonprincipalOuterMeshExponential (meshLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem mesh_boundary (Q N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] Q*N ≐ Q+meshLength N Q :=
  eq_add_of_le (le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN))

private theorem mesh_append (Q N L : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] meshLength (N+L) Q ≐ meshLength N Q+Q*L := by
  apply Common.monus_of_eq
  exact (by ipra_ring : Γ ⊢[PRAAx] Q*(N+L) ≐ Q*N+Q*L).eqTrans
    ((congrAdd (mesh_boundary Q N hN) (.eqRefl _)).eqTrans (add_assoc _ _ _))

private theorem stride_congr {a b k l : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (hj : Γ ⊢[PRAAx] k ≐ l) :
    Γ ⊢[PRAAx] strideProduct a k ≐ strideProduct b l := by
  ipra_congr (strideProduct (var 0) (var 1) : PTm 2) with [h,hj]

theorem gain_append (Q N L : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] (numerator Q (N+L) ≐ numerator Q N*gainNumerator (Q*N) (Q*L)) ⋏
      (denominator Q (N+L) ≐ denominator Q N*gainDenominator (Q*N) (Q*L)) := by
  let m := meshLength N Q
  let k := Q*L
  let P := num 128*Q
  have cut := mesh_append Q N L hN
  have boundary : Γ ⊢[PRAAx] num 128*(Q+m) ≐ num 128*(Q*N) :=
    congrMul (.eqRefl _) (mesh_boundary Q N hN).eqSymm
  have pn : Γ ⊢[PRAAx] P+num 128*m ≐ num 128*(Q*N) :=
    (by dsimp only [P]; ipra_ring : Γ ⊢[PRAAx] P+num 128*m ≐ num 128*(Q+m)).eqTrans boundary
  have pd : Γ ⊢[PRAAx] P+one+num 128*m ≐ num 128*(Q*N)+one :=
    (by ipra_ring : Γ ⊢[PRAAx] P+one+num 128*m ≐ (P+num 128*m)+one).eqTrans
      (congrAdd pn (.eqRefl _))
  exact .andI
    ((stride_congr (.eqRefl P) cut).eqTrans
      ((stride_split P m k).eqTrans (congrMul (.eqRefl _) (stride_congr pn (.eqRefl k)))))
    ((stride_congr (.eqRefl (P+one)) cut).eqTrans
      ((stride_split (P+one) m k).eqTrans (congrMul (.eqRefl _) (stride_congr pd (.eqRefl k)))))

private theorem one_mesh (Q : PTm n) : Γ ⊢[PRAAx] meshLength one Q ≐ zero :=
  Common.monus_of_eq ((Common.mul_one_right Q).eqTrans (add_zero Q).eqSymm)

private theorem numerator_one (Q : PTm n) : Γ ⊢[PRAAx] numerator Q one ≐ one :=
  (stride_congr (.eqRefl (num 128*Q)) (one_mesh Q)).eqTrans (stride_zero _)

private theorem denominator_one (Q : PTm n) : Γ ⊢[PRAAx] denominator Q one ≐ one :=
  (stride_congr (.eqRefl (num 128*Q+one)) (one_mesh Q)).eqTrans (stride_zero _)

private def blockLaw (Q t : PTm n) : Fm PTm n :=
  le (pw (num 257) t*numerator Q (unit t)) (pw (num 256) t*denominator Q (unit t))

ipra_subst blockLaw [GaussianCoefficientNameBounds.subst_unit,
  NonprincipalOuterGainDrop.subst_numerator,NonprincipalOuterGainDrop.subst_denominator]

private theorem block_zero (Q : PTm n) : Γ ⊢[PRAAx] blockLaw Q zero := by
  let X : PTm n := unit zero
  have hX : Γ ⊢[PRAAx] X ≐ one := pw_zero two
  have hp : Γ ⊢[PRAAx] numerator Q X ≐ one := by
    have e : Γ ⊢[PRAAx] numerator Q X ≐ numerator Q one := by
      ipra_congr (numerator (var 0) (var 1) : PTm 2) with [.eqRefl Q,hX]
    exact e.eqTrans (numerator_one Q)
  have hd : Γ ⊢[PRAAx] denominator Q X ≐ one := by
    have e : Γ ⊢[PRAAx] denominator Q X ≐ denominator Q one := by
      ipra_congr (denominator (var 0) (var 1) : PTm 2) with [.eqRefl Q,hX]
    exact e.eqTrans (denominator_one Q)
  exact le_congr (congrMul (pw_zero (num 257)) hp).eqSymm (congrMul (pw_zero (num 256)) hd).eqSymm
    (le_refl (one*one))

private theorem block_step (Q t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (old : Γ ⊢[PRAAx] blockLaw Q t) : Γ ⊢[PRAAx] blockLaw Q (succ t) := by
  let N := unit t
  let M := unit (succ t)
  let U := gainNumerator (Q*N) (Q*N)
  let V := gainDenominator (Q*N) (Q*N)
  have hN := unit_positive (Γ := Γ) t
  have doubling : Γ ⊢[PRAAx] M ≐ N+N := (pw_succ two t).eqTrans (by unfold N unit; ipra_ring)
  have split := gain_append Q N N hN
  have numd : Γ ⊢[PRAAx] numerator Q M ≐ numerator Q N*U := by
    have e : Γ ⊢[PRAAx] numerator Q M ≐ numerator Q (N+N) := by
      ipra_congr (numerator (var 0) (var 1) : PTm 2) with [.eqRefl Q,doubling]
    exact e.eqTrans split.andE₁
  have dend : Γ ⊢[PRAAx] denominator Q M ≐ denominator Q N*V := by
    have e : Γ ⊢[PRAAx] denominator Q M ≐ denominator Q (N+N) := by
      ipra_congr (denominator (var 0) (var 1) : PTm 2) with [.eqRefl Q,doubling]
    exact e.eqTrans split.andE₂
  have hblock := dyadic_block_gain (Q*N) (Common.one_le_mul Q N hQ hN)
  have h := Common.mul_le_mul old hblock
  have l : Γ ⊢[PRAAx] pw (num 257) (succ t)*numerator Q M ≐
      (pw (num 257) t*numerator Q N)*(num 257*U) :=
    (congrMul (pw_succ (num 257) t) numd).eqTrans (by ipra_ring)
  have r : Γ ⊢[PRAAx] pw (num 256) (succ t)*denominator Q M ≐
      (pw (num 256) t*denominator Q N)*(num 256*V) :=
    (congrMul (pw_succ (num 256) t) dend).eqTrans (by ipra_ring)
  exact le_congr l.eqSymm r.eqSymm h

theorem gain_at_dyadic_rows (Q t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (pw (num 257) t*numerator Q (unit t)) (pw (num 256) t*denominator Q (unit t)) := by
  have all : Γ ⊢[PRAAx] .all (blockLaw (Syn.shift Q) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_blockLaw]
    · exact block_zero Q
    · exact block_step _ _ (Order.shift_one_le hQ).wk Prf.hyp0
  change Γ ⊢[PRAAx] blockLaw Q t
  ipra_simpa_inst [subst_blockLaw] using all.allE t

private theorem half_after_group (s : PTm n) :
    Γ ⊢[PRAAx] le (unit s*pw (num 256) (num 257*s)) (pw (num 257) (num 257*s)) := by
  have step := pw_bernoulli_half (Γ := Γ) (num 256)
  exact le_congr ((pw_mul_bases two (pw (num 256) (num 257)) s).eqTrans
      (congrMul (.eqRefl _) (pw_pow (num 256) (num 257) s)))
    (pw_pow (num 257) (num 257) s) (pw_le_pw s step)

theorem gain_at_dyadic_precision (Q s : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    let N := unit (num 257*s)
    Γ ⊢[PRAAx] le (unit s*numerator Q N) (denominator Q N) := by
  let t := num 257*s
  let N := unit t
  let P := pw (num 256) t
  let X := numerator Q N
  have pow := gain_at_dyadic_rows Q t hQ
  have low := mul_le_mul_right X (half_after_group (Γ := Γ) s)
  have h := le_trans low pow
  have hp : Γ ⊢[PRAAx] le one P := pw_one_le (Common.one_le_succ (num 255)) t
  have align : Γ ⊢[PRAAx] unit s*pw (num 256) (num 257*s)*X ≐ P*(unit s*X) := by
    change Γ ⊢[PRAAx] unit s*P*X ≐ P*(unit s*X)
    ipra_ring
  exact Common.mul_cancel_le hp (le_congr align (.eqRefl _) h)

theorem gain_monotone_window (Q N L : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (numerator Q (N+L)*denominator Q N) (numerator Q N*denominator Q (N+L)) := by
  let QN := Q*N
  let k := Q*L
  let X := num 128*(QN+k)
  let U := gainNumerator QN k
  let V := gainDenominator QN k
  have hX := Common.one_le_mul (num 128) (QN+k) (Common.one_le_succ (num 127))
    (le_trans (Common.one_le_mul Q N hQ hN) (le_add_right QN k))
  have lo : Γ ⊢[PRAAx] le (X*U) ((X+k)*U) := mul_le_mul_right U (le_add_right X k)
  have cap : Γ ⊢[PRAAx] le U V :=
    Common.mul_cancel_le hX (le_trans lo (block_gain_bound QN (QN+k) k (le_refl _)))
  have split := gain_append Q N L hN
  have eqLeft : Γ ⊢[PRAAx] numerator Q (N+L)*denominator Q N ≐ (numerator Q N*denominator Q N)*U :=
    (congrMul split.andE₁ (.eqRefl _)).eqTrans (by ipra_ring)
  have eqRight : Γ ⊢[PRAAx] numerator Q N*denominator Q (N+L) ≐ (numerator Q N*denominator Q N)*V :=
    (congrMul (.eqRefl _) split.andE₂).eqTrans (by ipra_ring)
  exact le_congr eqLeft.eqSymm eqRight.eqSymm (mul_le_mul_left _ cap)

/-- At any row after the explicit geometric cutoff, the actual residual
product is bounded by one over the requested dyadic denominator. -/
theorem gain_bound (Q s N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le (unit (num 257*s)) N) :
    Γ ⊢[PRAAx] le (unit s*numerator Q N) (denominator Q N) := by
  let M := unit (num 257*s)
  let L := monus N M
  let A := denominator Q M
  have hM : Γ ⊢[PRAAx] le one M := unit_positive _
  have split : Γ ⊢[PRAAx] N ≐ M+L := eq_add_of_le hN
  have en : Γ ⊢[PRAAx] numerator Q (M+L) ≐ numerator Q N := by
    ipra_congr (numerator (var 0) (var 1) : PTm 2) with [.eqRefl Q,split.eqSymm]
  have ed : Γ ⊢[PRAAx] denominator Q (M+L) ≐ denominator Q N := by
    ipra_congr (denominator (var 0) (var 1) : PTm 2) with [.eqRefl Q,split.eqSymm]
  have mono := le_congr (congrMul en (.eqRefl A)) (congrMul (.eqRefl _) ed) (gain_monotone_window Q M L hQ hM)
  have first : Γ ⊢[PRAAx] le (A*(unit s*numerator Q N)) ((unit s*numerator Q M)*denominator Q N) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (unit s) mono)
  have second := mul_le_mul_right (denominator Q N) (gain_at_dyadic_precision Q s hQ)
  exact Common.mul_cancel_le (denominator_positive Q M) (le_trans first second)

theorem value_bound (Q s N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le (unit (num 257*s)) N) :
    Γ ⊢[PRAAx] bounded (value Q N) one (unit s) := by
  have hd := denominator_positive (Γ := Γ) Q N
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hd (unit_positive s)
    (le_congr (mul_comm _ _) (one_mul _).eqSymm (gain_bound Q s N hQ hN))
    (GaussianDominantPairAlgebra.radius_bounded _ _ hd)

/-- The total positive drop of a shifted window is bounded by the
residual at its initial row. -/
theorem sum_drop_bound (Q N L A D : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded (value Q N) A D) :
    Γ ⊢[PRAAx] bounded (NonprincipalOuterGainDrop.sumDrop Q N L) A D := by
  let x := NonprincipalOuterGainDrop.sumDrop Q N L
  let y := value Q (N+L)
  let z := value Q N
  have hx := GaussianRationalFiniteSum.sum_canonical (Γ := Γ) NonprincipalOuterGainDrop.dropBody L (pairT Q N)
  have px := NonprincipalOuterGainDrop.sumDrop_positive (Γ := Γ) Q N L
  have py := NonprincipalOuterGainDrop.value_positive (Γ := Γ) Q (N+L)
  have pz := NonprincipalOuterGainDrop.value_positive (Γ := Γ) Q N
  have cz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z :=
    GaussianRationalHorner.ofGaussian_canonical _ _ (denominator_positive Q N)
  have e := (RationalGaussianRealPart.real_add (Γ := Γ) x y).eqSymm.eqTrans
    (congrFst (NonprincipalOuterGainDrop.sum_telescope Q N L hQ hN))
  have smaller := RationalArgmin.rationalLE_congr (.eqRefl _) e
    (GaussianPositiveExponentialProduct.scalar_le_add (fstT x) (fstT y) hx.andE₂.andE₁ py.andE₂)
  have cap := (GaussianPositiveAxisBound.bounded_iff_scalar_le z A D cz pz hD).iffMp h
  exact (GaussianPositiveAxisBound.bounded_iff_scalar_le x A D hx px hD).iffMpr
    (RationalArgmin.transitive smaller cap)

theorem sum_drop_dyadic_bound (Q s N L : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le (unit (num 257*s)) N) :
    Γ ⊢[PRAAx] bounded (NonprincipalOuterGainDrop.sumDrop Q N L) one (unit s) :=
  sum_drop_bound Q N L one (unit s) hQ (le_trans (unit_positive _) hN) (unit_positive s)
    (value_bound Q s N hQ hN)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterGainDyadicRate
