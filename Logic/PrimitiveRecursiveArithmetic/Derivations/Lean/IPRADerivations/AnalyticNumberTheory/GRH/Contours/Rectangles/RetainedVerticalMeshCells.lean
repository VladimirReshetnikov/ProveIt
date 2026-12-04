import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourFold
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalContourClearance
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameReciprocal
import IPRADerivations.Probability.MedianWeighted

/-! # Exact object geometry and pole motion on a refined vertical mesh -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVerticalMeshCells

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_mul)
open ComplexLogarithmRemainder (code re im normSq normSq_eval scale eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_sub im_sub re_scale im_scale)
open GaussianRationalL1 (rawDen rawGaussian)
open GaussianRationalHorner (ofGaussian positive_product represents_rescale
  canonical_unique ofGaussian_canonical ofGaussian_represents represents_congr)
open GaussianRationalMetric (qsub qsub_represents qsub_canonical bounded_of_same_denominator distanceBounded)
open GaussianRationalReciprocal (reciprocal bounded_product bound_congr)
open GaussianRationalLowerBounds (lower norm_positive inverse_bound)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr distance_radius_mono)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianNamedDifference (difference_distance)
open RetainedHorizontalContourGeometry (centered)
open RetainedHorizontalContourClearance (rootGapDenominator)
open RetainedVerticalContourClearance (realGapNumerator realGuard real_guard_at factor_real_lower)
open RetainedLeftContourFold (queryRows query_lookup)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiplying both coordinates and their denominator preserves the literal
centered Gaussian rational. -/
theorem centered_rescale (J L S u v K : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] centered J L S u v ≐ centered J (K*L) (K*S) (K*u) (K*v) := by
  let x := code (⟨L,S*anchor J⟩ : ZT n) (⟨u,v⟩ : ZT n)
  let y := code (⟨K*L,(K*S)*anchor J⟩ : ZT n) (⟨K*u,K*v⟩ : ZT n)
  have hD := positive_product _ _ hK hS
  have scaled : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale K x) y := by
    apply equal_of_values
    · rw [re_scale]
      dsimp only [x,y]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · rw [im_scale]
      dsimp only [x,y]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact canonical_unique _ _ y (K*S) (ofGaussian_canonical x S hS)
    (ofGaussian_canonical y (K*S) hD) hD
    (represents_congr (.eqRefl _) scaled (mul_comm S K) (represents_rescale _ x S K (ofGaussian_represents x S hS)))
    (ofGaussian_represents y (K*S) hD)

/-- On a fixed real line the exact coordinate displacement is paid by
the cleared gap of the signed ordinate numerators. -/
theorem centered_ordinate_distance (J L S u v a b E : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (gap : Γ ⊢[PRAAx] le (ad (u+b) (v+a)) E) :
    Γ ⊢[PRAAx] distanceBounded (centered J L S u v) (centered J L S a b) E S := by
  let x := code (⟨L,S*anchor J⟩ : ZT n) (⟨u,v⟩ : ZT n)
  let y := code (⟨L,S*anchor J⟩ : ZT n) (⟨a,b⟩ : ZT n)
  let d := code (ZT.ofNat zero) (⟨u+b,v+a⟩ : ZT n)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub x y) d := by
    apply equal_of_values
    · rw [re_sub]
      dsimp only [x,y,d]
      rw [eval_re_code,eval_re_code,eval_re_code,ZT.toZ_ofNat]
      ipra_simps
      ring
    · rw [im_sub]
      dsimp only [x,y,d]
      rw [eval_im_code,eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  have difference : Γ ⊢[PRAAx] qsub (centered J L S u v) (centered J L S a b) ≐ ofGaussian d S :=
    canonical_unique _ _ d S (qsub_canonical _ _) (ofGaussian_canonical d S hS) hS
      (represents_congr (.eqRefl _) e (.eqRefl _)
        (qsub_represents _ _ x y S hS (ofGaussian_represents x S hS) (ofGaussian_represents y S hS)))
      (ofGaussian_represents d S hS)
  have reZero : Γ ⊢[PRAAx] zabs (re d) ≐ zero :=
    (zabs_congr (v := ZT.ofNat zero) (by dsimp only [d]; rw [eval_re_code])).eqTrans (GaussianL1.abs_ofNat zero)
  have imGap : Γ ⊢[PRAAx] zabs (im d) ≐ ad (u+b) (v+a) :=
    zabs_congr (v := ⟨u+b,v+a⟩) (by dsimp only [d]; rw [eval_im_code])
  have normEq : Γ ⊢[PRAAx] GaussianL1.norm1 d ≐ ad (u+b) (v+a) :=
    (congrAdd reZero imGap).eqTrans (zero_add _)
  have L1 := le_congr normEq.eqSymm (.eqRefl _) gap
  exact bound_congr difference.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_of_same_denominator hS (ofGaussian_represents d S hS)
      (le_trans (GaussianL1.normSq_le_norm1_square d) (Common.mul_le_mul L1 L1)))

/-- The fine index moves from its exact coincident coarse ordinate by
the remainder over the fine denominator. -/
def offset (K S j : PTm n) : PTm n :=
  ofGaussian (ComplexPhase.numerator (rem j K) zero) (K*S)

/-- The literal centered fine and coarse rows differ by the exact
pure imaginary displacement of the refinement remainder. -/
theorem centered_difference (J L S U K j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] qsub (centered J (K*L) (K*S) j (K*U)) (centered J L S (quo j K) U) ≐
      offset K S j := by
  let F := code (⟨K*L,(K*S)*anchor J⟩ : ZT n) (⟨j,K*U⟩ : ZT n)
  let C := code (⟨L,S*anchor J⟩ : ZT n) (⟨quo j K,U⟩ : ZT n)
  let D := K*S
  let d := ComplexPhase.numerator (rem j K) zero
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hK hS
  have cf := GaussianRationalSyntheticDivision.rescale_to (centered J L S (quo j K) U) C S K D
    (ofGaussian_represents _ _ hS) (mul_comm _ _)
  have sub := qsub_represents _ _ F (scale K C) D hD (ofGaussian_represents _ _ hD) cf
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub F (scale K C)) d := by
    apply equal_of_values
    · rw [re_sub,re_scale]
      dsimp only [F,C,d,ComplexPhase.numerator]
      rw [eval_re_code,eval_re_code,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
    · have hd := natEq ((div_mod_at (x := j) (Common.pos_of_one_le hK)).andE₁)
      rw [im_sub,im_scale]
      dsimp only [F,C,d,ComplexPhase.numerator]
      rw [eval_im_code,eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      linear_combination hd
  exact canonical_unique _ _ d D (qsub_canonical _ _) (ofGaussian_canonical _ _ hD) hD
    (represents_congr (.eqRefl _) eq (.eqRefl _) sub) (ofGaussian_represents _ _ hD)

private theorem offset_norm (K j : PTm n) :
    Γ ⊢[PRAAx] normSq (ComplexPhase.numerator (rem j K) zero) ≐ rem j K*rem j K := by
  apply deriveNat
  rw [normSq_eval]
  unfold ComplexPhase.numerator
  rw [eval_re_code,eval_im_code]
  simp only [ZT.toZ,ZT.ofNat]
  ipra_simps
  ring

theorem centered_distance (J L S U K j : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] distanceBounded (centered J (K*L) (K*S) j (K*U)) (centered J L S (quo j K) U)
      one S := by
  let f := centered J (K*L) (K*S) j (K*U)
  let c := centered J L S (quo j K) U
  let r := rem j K
  have hD := positive_product _ _ hK hS
  have hrem := le_of_lt (div_mod_at (x := j) (Common.pos_of_one_le hK)).andE₂
  have norm := bounded_of_same_denominator hD (ofGaussian_represents (ComplexPhase.numerator r zero) _ hD)
    (le_congr (offset_norm K j).eqSymm (.eqRefl _) (Common.mul_le_mul hrem hrem))
  have d : Γ ⊢[PRAAx] distanceBounded f c K (K*S) :=
    bound_congr (centered_difference J L S U K j hS hK).eqSymm (.eqRefl _) (.eqRefl _) norm
  exact distance_radius_mono _ _ _ _ _ _ hD hS
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_refl _)) d

theorem real_gap_scale (J L S r K : PTm n) :
    Γ ⊢[PRAAx] realGapNumerator J (K*L) (K*S) r ≐ K*realGapNumerator J L S r := by
  let g := re (rawGaussian r)
  let a := rawDen r*L+S*g.neg
  let b := rawDen r*(S*anchor J)+S*g.pos
  have e₀ : Γ ⊢[PRAAx] rawDen r*(K*L)+(K*S)*g.neg ≐ K*a := by dsimp only [a]; ipra_ring
  have e₁ : Γ ⊢[PRAAx] rawDen r*((K*S)*anchor J)+(K*S)*g.pos ≐ K*b := by dsimp only [b]; ipra_ring
  have e : Γ ⊢[PRAAx] ad (rawDen r*(K*L)+(K*S)*g.neg) (rawDen r*((K*S)*anchor J)+(K*S)*g.pos) ≐
      ad (K*a) (K*b) := by
    ipra_congr (ad (var 0) (var 1) : PTm 2) with [e₀,e₁] using [ad]
  exact e.eqTrans (ad_mul K a b)

theorem scale_real_gap (J L S r K A B : PTm n)
    (gap : Γ ⊢[PRAAx] le (A*rootGapDenominator S r) (B*realGapNumerator J L S r)) :
    Γ ⊢[PRAAx] le (A*rootGapDenominator (K*S) r) (B*realGapNumerator J (K*L) (K*S) r) := by
  have e : Γ ⊢[PRAAx] K*(B*realGapNumerator J L S r) ≐ B*(K*realGapNumerator J L S r) := by ipra_ring
  exact le_congr (by dsimp only [rootGapDenominator]; ipra_ring)
    (e.eqTrans (congrMul (.eqRefl _) (real_gap_scale J L S r K).eqSymm)) (mul_le_mul_left K gap)

private theorem inverse_distance_fraction (x z A B E D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] lower x A B) (hz : Γ ⊢[PRAAx] lower z A B)
    (dist : Γ ⊢[PRAAx] distanceBounded x z E D) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal x) (reciprocal z) (B*B*E) (A*A*D) := by
  have first := bounded_product _ _ _ _ _ _ hA hD (inverse_bound _ _ _ hA hB hx)
    (distance_symmetric _ _ _ _ hD dist)
  have last := bounded_product _ _ _ _ _ _ (positive_product _ _ hA hD) hA first (inverse_bound _ _ _ hA hB hz)
  exact bound_congr
    (GaussianNameReciprocal.inverse_difference x z (norm_positive _ _ _ hA hB hx) (norm_positive _ _ _ hA hB hz)).eqSymm
    (by ipra_ring) (by ipra_ring) last

/-- At the actual quotient-indexed coarse row, either root reciprocal
moves by at most the square of the certified inverse gap times the
coarse mesh size. -/
theorem pole_distance (J L S U K j r A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (gap : Γ ⊢[PRAAx] le (A*rootGapDenominator S r) (B*realGapNumerator J L S r)) :
    Γ ⊢[PRAAx] distanceBounded
      (reciprocal (qsub (centered J (K*L) (K*S) j (K*U)) r))
      (reciprocal (qsub (centered J L S (quo j K) U) r)) (B*B) (A*A*S) := by
  let f := centered J (K*L) (K*S) j (K*U)
  let c := centered J L S (quo j K) U
  have lo₀ := factor_real_lower J (K*L) (K*S) j (K*U) r A B
    (positive_product _ _ hK hS) hB (scale_real_gap J L S r K A B gap)
  have lo₁ := factor_real_lower J L S (quo j K) U r A B hS hB gap
  have delta : Γ ⊢[PRAAx] distanceBounded (qsub f r) (qsub c r) one S :=
    distance_congr (.eqRefl _) (.eqRefl _) (add_zero _) (.eqRefl _)
      (difference_distance f c r r one zero S hS (centered_distance J L S U K j hS hK)
        (distance_refl_zero r S hS))
  exact distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (inverse_distance_fraction _ _ A B one S hA hB hS lo₀ lo₁ delta)

theorem left_pole_cell (R J L S U K j i A B : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hj : Γ ⊢[PRAAx] lt j (K*(two*U))) (hi : Γ ⊢[PRAAx] lt i (length R))
    (hg : Γ ⊢[PRAAx] realGuard R J L S A B) :
    Γ ⊢[PRAAx] distanceBounded
      (reciprocal (qsub (entry (queryRows J (K*S) (K*L) (K*U)) j) (entry R i)))
      (reciprocal (qsub (entry (queryRows J S L U) (quo j K)) (entry R i))) (B*B) (A*A*S) := by
  let r := entry R i
  have hc := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hK) hj
  have hf : Γ ⊢[PRAAx] lt j (two*(K*U)) := lt_congr (.eqRefl _) (by ipra_ring) hj
  have f := query_lookup J (K*S) (K*L) (K*U) j hf
  have c := query_lookup J S L U (quo j K) hc
  have ef : Γ ⊢[PRAAx] reciprocal (qsub (entry (queryRows J (K*S) (K*L) (K*U)) j) r) ≐
      reciprocal (qsub (centered J (K*L) (K*S) j (K*U)) r) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [f,.eqRefl r]
  have ec : Γ ⊢[PRAAx] reciprocal (qsub (entry (queryRows J S L U) (quo j K)) r) ≐
      reciprocal (qsub (centered J L S (quo j K) U) r) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [c,.eqRefl r]
  exact distance_congr ef.eqSymm ec.eqSymm (.eqRefl _) (.eqRefl _)
    (pole_distance J L S U K j r A B hS hK hA hB (real_guard_at _ _ _ _ _ _ i hg hi))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVerticalMeshCells
