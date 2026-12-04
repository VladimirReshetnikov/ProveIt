import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorWeightedPole
import IPRADerivations.Probability.MedianWeighted

/-! # Exact translation and scaling of the weighted square cells -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorSquareCells

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (code scale oneCode normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_sub im_sub re_scale im_scale re_mul im_mul re_one im_one)
open GaussianRationalHorner (qmul qmul_canonical qmul_represents ofGaussian ofGaussian_represents
  ofGaussian_canonical canonical_unique represents_congr positive_product)
open GaussianRationalMetric (qsub qsub_represents qsub_canonical)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical)
open GaussianRationalLowerBounds (lower lower_from_representation reciprocal_identity_of_lower)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalSyntheticDivision (rescale_to qmul_congr qsub_congr qone)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open RetainedHorizontalContourGeometry (centered top_span bottom_span)
open RetainedInteriorRootSquare (strictInterior centerX centerY center_bounds realPositive realNegative imagPositive imagNegative)
open RetainedInteriorRootTrim (squareLower lower_plus_radius)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def offsetCode (K i j : PTm n) : PTm n := code (⟨i,K⟩ : ZT n) (⟨j,K⟩ : ZT n)

/-- Subtract the very same returned root from a square-local query.
The translated numerator is independent of the original selected rectangle. -/
theorem query_offset (J S L U r K i j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r) :
    let D := rawDen r
    let d := K*(S*D)
    let x := squareLower K (centerX J S r)+i
    let y := squareLower K (centerY S U r)+j
    Γ ⊢[PRAAx] qsub (centered J x d y (K*(U*D))) r ≐ ofGaussian (offsetCode K i j) d := by
  let D := rawDen r
  let d := K*(S*D)
  let x₀ := squareLower K (centerX J S r)
  let y₀ := squareLower K (centerY S U r)
  let A := code (⟨x₀+i,d*anchor J⟩ : ZT n) (⟨y₀+j,K*(U*D)⟩ : ZT n)
  let R := rawGaussian r
  let C := offsetCode K i j
  let z := centered J (x₀+i) d (y₀+j) (K*(U*D))
  have hd : Γ ⊢[PRAAx] le one d :=
    positive_product _ _ hK (positive_product _ _ hS (raw_den_positive r))
  have hs := center_bounds J S L U r hS hi
  have hcx : Γ ⊢[PRAAx] le one (centerX J S r) :=
    le_trans (Common.one_le_succ (L*D)) hs.andE₁
  have hcy : Γ ⊢[PRAAx] le one (centerY S U r) := hs.andE₂.andE₂.andE₁
  have hx : Γ ⊢[PRAAx] le (S*realNegative r) (S*realPositive J r) :=
    le_trans (le_add_left (S*realNegative r) (L*D)) (le_of_lt hi.andE₁)
  have hy := le_of_lt hi.andE₂.andE₂.andE₁
  have rr := rescale_to r R D (K*S) d (raw_represents (Γ := Γ) r) (by unfold d; ipra_ring)
  have orig := qsub_represents z r A (scale (K*S) R) d hd (ofGaussian_represents A d hd) rr
  have eq : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub A (scale (K*S) R)) C := by
    apply equal_of_values
    · rw [re_sub,re_scale]
      dsimp only [A,C,offsetCode,d]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ]
      have ex := natEq (eq_add_of_le hx)
      have low := natEq (lower_plus_radius K (centerX J S r) hcx)
      change 𝔞 (x₀+K) = 𝔞 (K*centerX J S r) at low
      simp only [centerX,realPositive,realNegative,Q.mk_add,Q.mk_mul,map_add,map_mul] at ex low
      dsimp only [R,D]
      ipra_simps
      linear_combination low - (𝔞 K)*ex
    · rw [im_sub,im_scale]
      dsimp only [A,C,offsetCode]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      have ey := natEq (eq_add_of_le hy)
      have low := natEq (lower_plus_radius K (centerY S U r) hcy)
      change 𝔞 (y₀+K) = 𝔞 (K*centerY S U r) at low
      simp only [centerY,imagPositive,imagNegative,Q.mk_add,Q.mk_mul,map_add,map_mul] at ey low
      dsimp only [R,D]
      ipra_simps
      linear_combination low - (𝔞 K)*ey
  exact canonical_unique _ _ C d (qsub_canonical _ _) (ofGaussian_canonical _ _ hd) hd
    (represents_congr (.eqRefl _) eq (.eqRefl _) orig) (ofGaussian_represents C d hd)

theorem offset_norm (K i j : PTm n) :
    Γ ⊢[PRAAx] normSq (offsetCode K i j) ≐ ad i K*ad i K+ad j K*ad j K := by
  have x := sq_nat (Γ := Γ) (⟨i,K⟩ : ZT n)
  have y := sq_nat (Γ := Γ) (⟨j,K⟩ : ZT n)
  rw [ZT.toZ_sq] at x y
  apply deriveNat
  rw [offsetCode,normSq_code,x,y]
  ipra_simps

theorem end_span (K i : PTm n) (hi : Γ ⊢[PRAAx] (i ≐ zero) ⋎ (i ≐ two*K)) :
    Γ ⊢[PRAAx] ad i K ≐ K := by
  have e : Γ ⊢[PRAAx] ad (two*K) K ≐ K := by
    have a : Γ ⊢[PRAAx] ad (two*K) K ≐ ad (K*two) (K*one) := by
      ipra_congr (ad (var 0) (var 1) : PTm 2) with [mul_comm _ _,(Common.mul_one_right K).eqSymm] using [ad]
    have b : Γ ⊢[PRAAx] ad two one ≐ one := by
      exact (congrAdd ((succ_monus_succ one zero).eqTrans (monus_zero one))
        ((succ_monus_succ zero one).eqTrans (zero_monus one))).eqTrans (add_zero one)
    exact a.eqTrans ((LeanProofs.IPRA.Probability.MedianWeighted.ad_mul K two one).eqTrans
      ((congrMul (.eqRefl K) b).eqTrans (Common.mul_one_right K)))
  have eq {Δ : List (Fm PTm n)} {t : PTm n} (p : Δ ⊢[PRAAx] i ≐ t) : Δ ⊢[PRAAx] ad i K ≐ ad t K := by
    ipra_congr (ad (var 0) (var 1) : PTm 2) with [p,.eqRefl K] using [ad]
  exact .orE hi ((eq Prf.hyp0).eqTrans (bottom_span K).wk) ((eq Prf.hyp0).eqTrans e.wk)

/-- Every cell of an original square edge has nonzero translated numerator. -/
theorem side_norm (K i j : PTm n)
    (he : Γ ⊢[PRAAx] ((i ≐ zero) ⋎ (i ≐ two*K)) ⋎ ((j ≐ zero) ⋎ (j ≐ two*K))) :
    Γ ⊢[PRAAx] le (K*K) (normSq (offsetCode K i j)) := by
  refine .orE he ?_ ?_
  · have h := end_span (Γ := ((i ≐ zero) ⋎ (i ≐ two*K)) :: Γ) K i Prf.hyp0
    exact le_congr (congrMul h h) (offset_norm K i j).eqSymm (le_add_right _ _)
  · have h := end_span (Γ := ((j ≐ zero) ⋎ (j ≐ two*K)) :: Γ) K j Prf.hyp0
    exact le_congr (congrMul h h) (offset_norm K i j).eqSymm (le_add_left _ _)

private theorem fraction_multiply (z D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (ofGaussian oneCode D) (ofGaussian z one) ≐ ofGaussian z D := by
  have h := qmul_represents _ _ oneCode z D one hD (le_refl one)
    (ofGaussian_represents oneCode D hD) (ofGaussian_represents z one (le_refl one))
  have e : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul oneCode z) z := by
    apply equal_of_values <;> simp only [re_mul,im_mul,re_one,im_one] <;> ring
  exact canonical_unique _ _ z D (qmul_canonical _ _) (ofGaussian_canonical _ _ hD) hD
    (represents_congr (.eqRefl _) e (Common.mul_one_right D) h) (ofGaussian_represents z D hD)

private theorem reciprocal_scaled_step (G δ c D K : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hK : Γ ⊢[PRAAx] le one K)
    (hn : Γ ⊢[PRAAx] le (K*K) (normSq G)) :
    Γ ⊢[PRAAx] qmul (qmul (ofGaussian δ D) c) (reciprocal (ofGaussian G D)) ≐
      qmul (qmul (ofGaussian δ one) c) (reciprocal (ofGaussian G one)) := by
  let u := ofGaussian G D
  let v := ofGaussian G one
  let l := ofGaussian oneCode D
  let w := qmul (ofGaussian δ one) c
  let ur := reciprocal u
  let vr := reciprocal v
  let F := qmul l ur
  have hu : Γ ⊢[PRAAx] lower u K D := lower_from_representation u G D K D hD hD
    (ofGaussian_represents G D hD)
    (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_left (D*D) hn))
  have hv : Γ ⊢[PRAAx] lower v K one := lower_from_representation v G one K one (le_refl one) (le_refl one)
    (ofGaussian_represents G one (le_refl one))
    (le_congr (by ipra_ring) (by ipra_ring) hn)
  have invu := reciprocal_identity_of_lower u K D hK hD hu
  have invv := reciprocal_identity_of_lower v K one hK (le_refl one) hv
  have e : Γ ⊢[PRAAx] qmul v F ≐ qone :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative v l).eqTrans (fraction_multiply G D hD)) (.eqRefl _)).eqTrans invu)
  have f : Γ ⊢[PRAAx] F ≐ vr :=
    ((qmul_associative vr v F).eqSymm.eqTrans
      ((qmul_congr ((qmul_commutative vr v).eqTrans invv) (.eqRefl _)).eqTrans
        ((qmul_commutative qone F).eqTrans (qmul_one_right F (qmul_canonical _ _))))).eqSymm.eqTrans
      ((qmul_congr (.eqRefl vr) e).eqTrans (qmul_one_right vr (reciprocal_canonical _)))
  exact (qmul_congr (qmul_congr (fraction_multiply δ D hD).eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
    ((qmul_congr (qmul_associative l _ _ ) (.eqRefl _)).eqTrans
      ((qmul_associative l w ur).eqTrans ((commute_nested l w ur).eqTrans (qmul_congr (.eqRefl w) f))))

/-- A literal differential with Gaussian numerator delta cancels the
refined denominator of the root offset. On a boundary cell the result
depends only on local integer coordinates and the original coefficient. -/
theorem scaled_square_cell (J S L U r K i j δ c : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (he : Γ ⊢[PRAAx] ((i ≐ zero) ⋎ (i ≐ two*K)) ⋎ ((j ≐ zero) ⋎ (j ≐ two*K))) :
    let D := rawDen r
    let d := K*(S*D)
    let x := squareLower K (centerX J S r)+i
    let y := squareLower K (centerY S U r)+j
    Γ ⊢[PRAAx] RetainedInteriorWeightedPole.weightedPole (ofGaussian δ d) c r (centered J x d y (K*(U*D))) ≐
      qmul (qmul (ofGaussian δ one) c) (reciprocal (ofGaussian (offsetCode K i j) one)) := by
  let D := rawDen r
  let d := K*(S*D)
  have hd : Γ ⊢[PRAAx] le one d :=
    positive_product _ _ hK (positive_product _ _ hS (raw_den_positive r))
  have e := query_offset J S L U r K i j hS hK hi
  let x := squareLower K (centerX J S r)+i
  let y := squareLower K (centerY S U r)+j
  have inverse : Γ ⊢[PRAAx] reciprocal (qsub (centered J x d y (K*(U*D))) r) ≐
      reciprocal (ofGaussian (offsetCode K i j) d) := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [e]
  exact (qmul_congr (.eqRefl _) inverse).eqTrans
    (reciprocal_scaled_step (offsetCode K i j) δ c d K hd hK (side_norm K i j he))

/-- The original compiled horizontal pole cell, with its mesh scale
canceled algebraically at either horizontal side of the selected square. -/
theorem horizontal_square_at (J S L U r K i j c : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (he : Γ ⊢[PRAAx] (j ≐ zero) ⋎ (j ≐ two*K)) :
    let D := rawDen r
    let d := K*(S*D)
    let x := squareLower K (centerX J S r)+i
    let y := squareLower K (centerY S U r)+j
    Γ ⊢[PRAAx] ap3 RetainedInteriorWeightedPole.horizontalF x y
      (RetainedInteriorWeightedPole.data J d (K*(U*D)) r c) ≐
      qmul (qmul (ofGaussian oneCode one) c) (reciprocal (ofGaussian (offsetCode K i j) one)) := by
  let D := rawDen r
  let d := K*(S*D)
  let x := squareLower K (centerX J S r)+i
  let y := squareLower K (centerY S U r)+j
  exact (RetainedInteriorWeightedPole.horizontal_at x y J d (K*(U*D)) r c).eqTrans
    (scaled_square_cell J S L U r K i j oneCode c hS hK hi (.orI₂ he))

/-- The original compiled vertical pole cell after canceling the mesh
scale. Its Gaussian differential is the original positive imaginary unit. -/
theorem vertical_square_at (J S L U r K i j c : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hi : Γ ⊢[PRAAx] strictInterior J S L U r)
    (he : Γ ⊢[PRAAx] (i ≐ zero) ⋎ (i ≐ two*K)) :
    let D := rawDen r
    let d := K*(S*D)
    let x := squareLower K (centerX J S r)+i
    let y := squareLower K (centerY S U r)+j
    Γ ⊢[PRAAx] ap3 RetainedInteriorWeightedPole.verticalF y x
      (RetainedInteriorWeightedPole.data J d (K*(U*D)) r c) ≐
      qmul (qmul (ofGaussian (ComplexPhase.numerator one zero) one) c)
        (reciprocal (ofGaussian (offsetCode K i j) one)) := by
  let D := rawDen r
  let d := K*(S*D)
  let x := squareLower K (centerX J S r)+i
  let y := squareLower K (centerY S U r)+j
  exact (RetainedInteriorWeightedPole.vertical_at x y J d (K*(U*D)) r c).eqTrans
    (scaled_square_cell J S L U r K i j (ComplexPhase.numerator one zero) c hS hK hi (.orI₁ he))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorSquareCells
