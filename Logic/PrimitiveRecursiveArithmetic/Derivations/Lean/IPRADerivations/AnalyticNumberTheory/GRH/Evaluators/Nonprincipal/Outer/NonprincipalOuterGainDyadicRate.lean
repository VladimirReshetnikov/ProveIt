import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterGainDrop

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
open NonprincipalOuterExponentialTelescope
  (gainNumerator gainDenominator gainNumeratorAt gainDenominatorAt strideProductAt stride_zero_at stride_positive_at)
open NonprincipalOuterGainBlocks (stride_split_at block_gain_bound_at dyadic_block_gain_at)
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

private def blockBase (f : ℕ) : PTm n := two*succ (num f)

def blockWidth (f : ℕ) : PTm n := succ (blockBase f)
ipra_subst blockWidth [blockBase, PTm.subst_num, two]

private theorem block_base_positive (f : ℕ) : Γ ⊢[PRAAx] le one (blockBase f) :=
  Common.one_le_mul _ _ Common.one_le_two (Common.one_le_succ (num f))

def numeratorAt (f : ℕ) (Q N : PTm n) : PTm n := gainNumeratorAt f Q (meshLength N Q)
def denominatorAt (f : ℕ) (Q N : PTm n) : PTm n := gainDenominatorAt f Q (meshLength N Q)

ipra_subst numeratorAt [NonprincipalOuterMeshExponential.meshLength]
ipra_subst denominatorAt [NonprincipalOuterMeshExponential.meshLength]

theorem denominator_positive_at (f : ℕ) (Q N : PTm n) : Γ ⊢[PRAAx] le one (denominatorAt f Q N) :=
  stride_positive_at f _ _ (le_add_left one _)

private theorem stride_congr_at (f : ℕ) {a b k l : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) (hj : Γ ⊢[PRAAx] k ≐ l) :
    Γ ⊢[PRAAx] strideProductAt f a k ≐ strideProductAt f b l := by
  ipra_congr (strideProductAt f (var 0) (var 1) : PTm 2) with [h,hj]

theorem gain_append_at (f : ℕ) (Q N L : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] (numeratorAt f Q (N+L) ≐ numeratorAt f Q N*gainNumeratorAt f (Q*N) (Q*L)) ⋏
      (denominatorAt f Q (N+L) ≐ denominatorAt f Q N*gainDenominatorAt f (Q*N) (Q*L)) := by
  let m := meshLength N Q
  let k := Q*L
  let P := succ (num f)*Q
  have cut := mesh_append Q N L hN
  have boundary : Γ ⊢[PRAAx] succ (num f)*(Q+m) ≐ succ (num f)*(Q*N) :=
    congrMul (.eqRefl _) (mesh_boundary Q N hN).eqSymm
  have pn : Γ ⊢[PRAAx] P+succ (num f)*m ≐ succ (num f)*(Q*N) :=
    (by dsimp only [P]; ipra_ring : Γ ⊢[PRAAx] P+succ (num f)*m ≐ succ (num f)*(Q+m)).eqTrans boundary
  have pd : Γ ⊢[PRAAx] P+one+succ (num f)*m ≐ succ (num f)*(Q*N)+one :=
    (by ipra_ring : Γ ⊢[PRAAx] P+one+succ (num f)*m ≐ (P+succ (num f)*m)+one).eqTrans
      (congrAdd pn (.eqRefl _))
  exact .andI
    ((stride_congr_at f (.eqRefl P) cut).eqTrans
      ((stride_split_at f P m k).eqTrans (congrMul (.eqRefl _) (stride_congr_at f pn (.eqRefl k)))))
    ((stride_congr_at f (.eqRefl (P+one)) cut).eqTrans
      ((stride_split_at f (P+one) m k).eqTrans (congrMul (.eqRefl _) (stride_congr_at f pd (.eqRefl k)))))

private theorem one_mesh (Q : PTm n) : Γ ⊢[PRAAx] meshLength one Q ≐ zero :=
  Common.monus_of_eq ((Common.mul_one_right Q).eqTrans (add_zero Q).eqSymm)

private theorem numerator_one_at (f : ℕ) (Q : PTm n) : Γ ⊢[PRAAx] numeratorAt f Q one ≐ one :=
  (stride_congr_at f (.eqRefl (succ (num f)*Q)) (one_mesh Q)).eqTrans (stride_zero_at f _)

private theorem denominator_one_at (f : ℕ) (Q : PTm n) : Γ ⊢[PRAAx] denominatorAt f Q one ≐ one :=
  (stride_congr_at f (.eqRefl (succ (num f)*Q+one)) (one_mesh Q)).eqTrans (stride_zero_at f _)

private def blockLaw_at (f : ℕ) (Q t : PTm n) : Fm PTm n :=
  le (pw (blockWidth f) t*numeratorAt f Q (unit t)) (pw (blockBase f) t*denominatorAt f Q (unit t))

ipra_subst blockLaw_at [GaussianCoefficientNameBounds.subst_unit,
  subst_numeratorAt,subst_denominatorAt,blockWidth,blockBase,PTm.subst_num,two]

private theorem block_zero_at (f : ℕ) (Q : PTm n) : Γ ⊢[PRAAx] blockLaw_at f Q zero := by
  let X : PTm n := unit zero
  have hX : Γ ⊢[PRAAx] X ≐ one := pw_zero two
  have hp : Γ ⊢[PRAAx] numeratorAt f Q X ≐ one := by
    have e : Γ ⊢[PRAAx] numeratorAt f Q X ≐ numeratorAt f Q one := by
      ipra_congr (numeratorAt f (var 0) (var 1) : PTm 2) with [.eqRefl Q,hX]
    exact e.eqTrans (numerator_one_at f Q)
  have hd : Γ ⊢[PRAAx] denominatorAt f Q X ≐ one := by
    have e : Γ ⊢[PRAAx] denominatorAt f Q X ≐ denominatorAt f Q one := by
      ipra_congr (denominatorAt f (var 0) (var 1) : PTm 2) with [.eqRefl Q,hX]
    exact e.eqTrans (denominator_one_at f Q)
  exact le_congr (congrMul (pw_zero (blockWidth f)) hp).eqSymm (congrMul (pw_zero (blockBase f)) hd).eqSymm
    (le_refl (one*one))

private theorem block_step_at (f : ℕ) (Q t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (old : Γ ⊢[PRAAx] blockLaw_at f Q t) : Γ ⊢[PRAAx] blockLaw_at f Q (succ t) := by
  let N := unit t
  let M := unit (succ t)
  let U := gainNumeratorAt f (Q*N) (Q*N)
  let V := gainDenominatorAt f (Q*N) (Q*N)
  have hN := unit_positive (Γ := Γ) t
  have doubling : Γ ⊢[PRAAx] M ≐ N+N := (pw_succ two t).eqTrans (by unfold N unit; ipra_ring)
  have split := gain_append_at f Q N N hN
  have numd : Γ ⊢[PRAAx] numeratorAt f Q M ≐ numeratorAt f Q N*U := by
    have e : Γ ⊢[PRAAx] numeratorAt f Q M ≐ numeratorAt f Q (N+N) := by
      ipra_congr (numeratorAt f (var 0) (var 1) : PTm 2) with [.eqRefl Q,doubling]
    exact e.eqTrans split.andE₁
  have dend : Γ ⊢[PRAAx] denominatorAt f Q M ≐ denominatorAt f Q N*V := by
    have e : Γ ⊢[PRAAx] denominatorAt f Q M ≐ denominatorAt f Q (N+N) := by
      ipra_congr (denominatorAt f (var 0) (var 1) : PTm 2) with [.eqRefl Q,doubling]
    exact e.eqTrans split.andE₂
  have hblock := dyadic_block_gain_at f (Q*N) (Common.one_le_mul Q N hQ hN)
  have h := Common.mul_le_mul old hblock
  have l : Γ ⊢[PRAAx] pw (blockWidth f) (succ t)*numeratorAt f Q M ≐
      (pw (blockWidth f) t*numeratorAt f Q N)*(blockWidth f*U) :=
    (congrMul (pw_succ (blockWidth f) t) numd).eqTrans (by ipra_ring)
  have r : Γ ⊢[PRAAx] pw (blockBase f) (succ t)*denominatorAt f Q M ≐
      (pw (blockBase f) t*denominatorAt f Q N)*(blockBase f*V) :=
    (congrMul (pw_succ (blockBase f) t) dend).eqTrans (by ipra_ring)
  exact le_congr l.eqSymm r.eqSymm h

theorem gain_at_dyadic_rows_at (f : ℕ) (Q t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (pw (blockWidth f) t*numeratorAt f Q (unit t)) (pw (blockBase f) t*denominatorAt f Q (unit t)) := by
  have all : Γ ⊢[PRAAx] .all (blockLaw_at f (Syn.shift Q) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_blockLaw_at]
    · exact block_zero_at f Q
    · exact block_step_at f _ _ (Order.shift_one_le hQ).wk Prf.hyp0
  change Γ ⊢[PRAAx] blockLaw_at f Q t
  ipra_simpa_inst [subst_blockLaw_at] using all.allE t

private theorem half_after_group_at (f : ℕ) (s : PTm n) :
    Γ ⊢[PRAAx] le (unit s*pw (blockBase f) (blockWidth f*s)) (pw (blockWidth f) (blockWidth f*s)) := by
  have step := pw_bernoulli_half (Γ := Γ) (blockBase f)
  exact le_congr ((pw_mul_bases two (pw (blockBase f) (blockWidth f)) s).eqTrans
      (congrMul (.eqRefl _) (pw_pow (blockBase f) (blockWidth f) s)))
    (pw_pow (blockWidth f) (blockWidth f) s) (pw_le_pw s step)

theorem gain_at_dyadic_precision_at (f : ℕ) (Q s : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    let N := unit (blockWidth f*s)
    Γ ⊢[PRAAx] le (unit s*numeratorAt f Q N) (denominatorAt f Q N) := by
  let t := blockWidth f*s
  let N := unit t
  let P := pw (blockBase f) t
  let X := numeratorAt f Q N
  have pow := gain_at_dyadic_rows_at f Q t hQ
  have low := mul_le_mul_right X (half_after_group_at (Γ := Γ) f s)
  have h := le_trans low pow
  have hp : Γ ⊢[PRAAx] le one P := pw_one_le (block_base_positive f) t
  have align : Γ ⊢[PRAAx] unit s*pw (blockBase f) (blockWidth f*s)*X ≐ P*(unit s*X) := by
    change Γ ⊢[PRAAx] unit s*P*X ≐ P*(unit s*X)
    ipra_ring
  exact Common.mul_cancel_le hp (le_congr align (.eqRefl _) h)

theorem gain_monotone_window_at (f : ℕ) (Q N L : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (numeratorAt f Q (N+L)*denominatorAt f Q N) (numeratorAt f Q N*denominatorAt f Q (N+L)) := by
  let QN := Q*N
  let k := Q*L
  let X := succ (num f)*(QN+k)
  let U := gainNumeratorAt f QN k
  let V := gainDenominatorAt f QN k
  have hX := Common.one_le_mul (succ (num f)) (QN+k) (Common.one_le_succ (num f))
    (le_trans (Common.one_le_mul Q N hQ hN) (le_add_right QN k))
  have lo : Γ ⊢[PRAAx] le (X*U) ((X+k)*U) := mul_le_mul_right U (le_add_right X k)
  have cap : Γ ⊢[PRAAx] le U V :=
    Common.mul_cancel_le hX (le_trans lo (block_gain_bound_at f QN (QN+k) k (le_refl _)))
  have split := gain_append_at f Q N L hN
  have eqLeft : Γ ⊢[PRAAx] numeratorAt f Q (N+L)*denominatorAt f Q N ≐ (numeratorAt f Q N*denominatorAt f Q N)*U :=
    (congrMul split.andE₁ (.eqRefl _)).eqTrans (by ipra_ring)
  have eqRight : Γ ⊢[PRAAx] numeratorAt f Q N*denominatorAt f Q (N+L) ≐ (numeratorAt f Q N*denominatorAt f Q N)*V :=
    (congrMul (.eqRefl _) split.andE₂).eqTrans (by ipra_ring)
  exact le_congr eqLeft.eqSymm eqRight.eqSymm (mul_le_mul_left _ cap)

/-- At any row after the explicit geometric cutoff, the actual residual
product is bounded by one over the requested dyadic denominator. -/
theorem gain_bound_at (f : ℕ) (Q s N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) N) :
    Γ ⊢[PRAAx] le (unit s*numeratorAt f Q N) (denominatorAt f Q N) := by
  let M := unit (blockWidth f*s)
  let L := monus N M
  let A := denominatorAt f Q M
  have hM : Γ ⊢[PRAAx] le one M := unit_positive _
  have split : Γ ⊢[PRAAx] N ≐ M+L := eq_add_of_le hN
  have en : Γ ⊢[PRAAx] numeratorAt f Q (M+L) ≐ numeratorAt f Q N := by
    ipra_congr (numeratorAt f (var 0) (var 1) : PTm 2) with [.eqRefl Q,split.eqSymm]
  have ed : Γ ⊢[PRAAx] denominatorAt f Q (M+L) ≐ denominatorAt f Q N := by
    ipra_congr (denominatorAt f (var 0) (var 1) : PTm 2) with [.eqRefl Q,split.eqSymm]
  have mono := le_congr (congrMul en (.eqRefl A)) (congrMul (.eqRefl _) ed) (gain_monotone_window_at f Q M L hQ hM)
  have first : Γ ⊢[PRAAx] le (A*(unit s*numeratorAt f Q N)) ((unit s*numeratorAt f Q M)*denominatorAt f Q N) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (unit s) mono)
  have second := mul_le_mul_right (denominatorAt f Q N) (gain_at_dyadic_precision_at f Q s hQ)
  exact Common.mul_cancel_le (denominator_positive_at f Q M) (le_trans first second)

theorem gain_append (Q N L : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] (numerator Q (N+L) ≐ numerator Q N*gainNumerator (Q*N) (Q*L)) ⋏
      (denominator Q (N+L) ≐ denominator Q N*gainDenominator (Q*N) (Q*L)) :=
  gain_append_at 127 Q N L hN

theorem gain_at_dyadic_rows (Q t : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (pw (num 257) t*numerator Q (unit t)) (pw (num 256) t*denominator Q (unit t)) :=
  le_congr (congrMul (congrAp2 powF (.eqRefl t) (by unfold blockWidth blockBase; ipra_ring)) (.eqRefl _))
    (congrMul (congrAp2 powF (.eqRefl t) (by unfold blockBase; ipra_ring)) (.eqRefl _))
    (gain_at_dyadic_rows_at 127 Q t hQ)

theorem gain_monotone_window (Q N L : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (numerator Q (N+L)*denominator Q N) (numerator Q N*denominator Q (N+L)) :=
  gain_monotone_window_at 127 Q N L hQ hN

theorem gain_bound (Q s N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le (unit (num 257*s)) N) :
    Γ ⊢[PRAAx] le (unit s*numerator Q N) (denominator Q N) :=
  gain_bound_at 127 Q s N hQ (le_congr (congrAp2 powF (by unfold blockWidth blockBase; ipra_ring)
    (.eqRefl two)) (.eqRefl N) hN)

theorem gain_at_dyadic_precision (Q s : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    let N := unit (num 257*s)
    Γ ⊢[PRAAx] le (unit s*numerator Q N) (denominator Q N) :=
  gain_bound Q s _ hQ (le_refl _)

theorem value_bound_at (f : ℕ) (Q s N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) N) :
    Γ ⊢[PRAAx] bounded (NonprincipalOuterGainDrop.valueAt f Q N) one (unit s) := by
  have hd := denominator_positive_at (Γ := Γ) f Q N
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hd (unit_positive s)
    (le_congr (mul_comm _ _) (one_mul _).eqSymm (gain_bound_at f Q s N hQ hN))
    (GaussianDominantPairAlgebra.radius_bounded _ _ hd)

/-- The total positive drop of a shifted window is bounded by the
residual at its initial row. -/
theorem sum_drop_bound_at (f : ℕ) (Q N L A D : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded (NonprincipalOuterGainDrop.valueAt f Q N) A D) :
    Γ ⊢[PRAAx] bounded (NonprincipalOuterGainDrop.sumDropAt f Q N L) A D := by
  let x := NonprincipalOuterGainDrop.sumDropAt f Q N L
  let y := NonprincipalOuterGainDrop.valueAt f Q (N+L)
  let z := NonprincipalOuterGainDrop.valueAt f Q N
  have hx := GaussianRationalFiniteSum.sum_canonical (Γ := Γ) (NonprincipalOuterGainDrop.dropBodyAt f) L (pairT Q N)
  have px := NonprincipalOuterGainDrop.sumDrop_positive_at (Γ := Γ) f Q N L
  have py := NonprincipalOuterGainDrop.value_positive_at (Γ := Γ) f Q (N+L)
  have pz := NonprincipalOuterGainDrop.value_positive_at (Γ := Γ) f Q N
  have cz : Γ ⊢[PRAAx] GaussianRationalHorner.canonical z :=
    GaussianRationalHorner.ofGaussian_canonical _ _ (denominator_positive_at f Q N)
  have e := (RationalGaussianRealPart.real_add (Γ := Γ) x y).eqSymm.eqTrans
    (congrFst (NonprincipalOuterGainDrop.sum_telescope_at f Q N L hQ hN))
  have smaller := RationalArgmin.rationalLE_congr (.eqRefl _) e
    (GaussianPositiveExponentialProduct.scalar_le_add (fstT x) (fstT y) hx.andE₂.andE₁ py.andE₂)
  have cap := (GaussianPositiveAxisBound.bounded_iff_scalar_le z A D cz pz hD).iffMp h
  exact (GaussianPositiveAxisBound.bounded_iff_scalar_le x A D hx px hD).iffMpr
    (RationalArgmin.transitive smaller cap)

theorem sum_drop_dyadic_bound_at (f : ℕ) (Q s N L : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) N) :
    Γ ⊢[PRAAx] bounded (NonprincipalOuterGainDrop.sumDropAt f Q N L) one (unit s) :=
  sum_drop_bound_at f Q N L one (unit s) hQ (le_trans (unit_positive _) hN) (unit_positive s)
    (value_bound_at f Q s N hQ hN)

theorem value_bound (Q s N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le (unit (num 257*s)) N) :
    Γ ⊢[PRAAx] bounded (value Q N) one (unit s) :=
by
  have hN' : Γ ⊢[PRAAx] le (unit (blockWidth 127*s)) N :=
    le_congr (congrAp2 powF (by unfold blockWidth blockBase; ipra_ring) (.eqRefl two)) (.eqRefl _) hN
  exact value_bound_at 127 Q s N hQ hN'

theorem sum_drop_bound (Q N L A D : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded (value Q N) A D) :
    Γ ⊢[PRAAx] bounded (NonprincipalOuterGainDrop.sumDrop Q N L) A D :=
  sum_drop_bound_at 127 Q N L A D hQ hN hD h

theorem sum_drop_dyadic_bound (Q s N L : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le (unit (num 257*s)) N) :
    Γ ⊢[PRAAx] bounded (NonprincipalOuterGainDrop.sumDrop Q N L) one (unit s) :=
by
  have hN' : Γ ⊢[PRAAx] le (unit (blockWidth 127*s)) N :=
    le_congr (congrAp2 powF (by unfold blockWidth blockBase; ipra_ring) (.eqRefl two)) (.eqRefl _) hN
  exact sum_drop_dyadic_bound_at 127 Q s N L hQ hN'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterGainDyadicRate
