import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostGridBounds

/-! # Box bounds for large samples on the prescribed horizontal grid -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostBoxes

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (le_add_ad)
open GaussianRationalMetric (qsub)
open GaussianRationalL1 (rawDen rawGaussian)
open ComplexLogarithmRemainder (re im)
open RetainedHorizontalContourClearance (rootGapDenominator rootGapNumerator)
open RetainedVerticalContourClearance (realGapNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalForbiddenHeight (signedGap)
open RetainedHorizontalPassingMark (quadratureCount valueRounding)
open RetainedHorizontalCostSample (reportPoint roundedNumerator)
open RetainedHorizontalCostGridBounds (report_pole_le_of_height_gap report_pole_le_of_real_gap)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact input to the report's disk-masked weighted sum. -/
def poleAt (J R b i r : PTm n) (top : Bool) : PTm n :=
  roundedNumerator (valueRounding R) (safetyDenominator R) (qsub (reportPoint J R b (quadratureCount R) i top) r)

/-- A sample above a positive integer threshold lies within its inverse
threshold of the root in both coordinates. -/
theorem pole_large_gaps (J R b i r T : PTm n) (top : Bool) (pos : Γ ⊢[PRAAx] le one T)
    (high : Γ ⊢[PRAAx] lt (valueRounding R*T) (poleAt J R b i r top)) :
    let S := num 4*quadratureCount R
    let X := quadratureCount R+num 7*i
    Γ ⊢[PRAAx]
      lt (T*signedGap J R b r top) (one*rootGapDenominator (reportHeightDivisions R) r) ⋏
      lt (T*realGapNumerator J X S r) (one*rootGapDenominator S r) := by
  intro S X
  let u := valueRounding R*T
  have pay : Γ ⊢[PRAAx] le (valueRounding R*T) (u*one) :=
    le_congr (.eqRefl _) (Common.mul_one_right u).eqSymm (le_refl _)
  refine .andI ?_ ?_
  · refine .orE (lt_or_le (T*signedGap J R b r top) (one*rootGapDenominator (reportHeightDivisions R) r))
      Prf.hyp0 ?_
    exact le_lt_absurd _ (report_pole_le_of_height_gap J R b i r u one T top pos.wk pay.wk Prf.hyp0) high.wk
  · refine .orE (lt_or_le (T*realGapNumerator J X S r) (one*rootGapDenominator S r)) Prf.hyp0 ?_
    exact le_lt_absurd _ (report_pole_le_of_real_gap J R b i r u one T top pos.wk pay.wk Prf.hyp0) high.wk

private theorem ad_congr {x y x' y' : PTm n} (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y') :
    Γ ⊢[PRAAx] ad x y ≐ ad x' y' := by
  ipra_congr (ad (var 0) (var 1) : PTm 2) with [hx, hy] using [ad]

private theorem add_le_lt {a b c d : PTm n}
    (h : Γ ⊢[PRAAx] le a b) (g : Γ ⊢[PRAAx] lt c d) : Γ ⊢[PRAAx] lt (a+c) (b+d) :=
  le_congr (add_succ _ _) (.eqRefl _) (add_le_add₂ h g)

private theorem affine_gap_span (b c d C Z M T : PTm n)
    (hb : Γ ⊢[PRAAx] lt (T*ad (d*b+C) Z) (M*d))
    (hc : Γ ⊢[PRAAx] lt (T*ad (d*c+C) Z) (M*d)) :
    Γ ⊢[PRAAx] lt (T*c) (T*b+two*M) := by
  let x := d*b+C
  let y := d*c+C
  have xz : Γ ⊢[PRAAx] le Z (x+ad x Z) :=
    le_congr (.eqRefl _) (congrAdd (.eqRefl _) (add_comm _ _)) (le_add_ad Z x)
  have yx : Γ ⊢[PRAAx] le y (x+(ad x Z+ad y Z)) :=
    le_trans (le_add_ad y Z) (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (ad y Z) xz))
  have close : Γ ⊢[PRAAx] lt (T*(ad x Z+ad y Z)) (d*(two*M)) :=
    lt_congr (by ipra_ring) (by ipra_ring) (add_le_lt (le_of_lt hb) hc)
  have early : Γ ⊢[PRAAx] lt (T*y) (T*x+d*(two*M)) :=
    lt_of_le_of_lt (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left T yx))
      (add_le_lt (le_refl (T*x)) close)
  have canceled : Γ ⊢[PRAAx] lt (T*C+d*(T*c)) (T*C+d*(T*b+two*M)) :=
    lt_congr (by dsimp only [y]; ipra_ring) (by dsimp only [x]; ipra_ring) early
  have smaller : Γ ⊢[PRAAx] lt (d*(T*c)) (d*(T*b+two*M)) :=
    .orE (lt_or_le (d*(T*c)) (d*(T*b+two*M))) Prf.hyp0
      (le_lt_absurd _ (add_le_add_left (T*C) Prf.hyp0) canceled.wk)
  exact Order.lt_of_mul_lt_mul_left smaller

theorem height_gap_span (J R b c r T : PTm n) (top : Bool)
    (hb : Γ ⊢[PRAAx] lt (T*signedGap J R b r top) (one*rootGapDenominator (reportHeightDivisions R) r))
    (hc : Γ ⊢[PRAAx] lt (T*signedGap J R c r top) (one*rootGapDenominator (reportHeightDivisions R) r)) :
    Γ ⊢[PRAAx] lt (T*c) (T*b+two*reportHeightDivisions R) := by
  let M := reportHeightDivisions R
  let d := rawDen r
  let v := im (rawGaussian r)
  let C := d*(J*M)+M*(if top then v.neg else v.pos)
  let Z := M*(if top then v.pos else v.neg)
  have affine (p : PTm n) : Γ ⊢[PRAAx] signedGap J R p r top ≐ ad (d*p+C) Z := by
    cases top <;> simp only [signedGap, rootGapNumerator, C, Z, v, d, M, Bool.false_eq_true, if_false, if_true]
    · exact (add_comm _ _).eqTrans (ad_congr (by ipra_ring) (by ipra_ring))
    · exact ad_congr (by ipra_ring) (by ipra_ring)
  exact affine_gap_span b c d C Z M T
    (lt_congr (congrMul (.eqRefl T) (affine b)) (one_mul _) hb)
    (lt_congr (congrMul (.eqRefl T) (affine c)) (one_mul _) hc)

theorem real_affine_gap_span (J A S i j r T : PTm n)
    (hi : Γ ⊢[PRAAx] lt (T*realGapNumerator J (A+i) S r) (one*rootGapDenominator S r))
    (hj : Γ ⊢[PRAAx] lt (T*realGapNumerator J (A+j) S r) (one*rootGapDenominator S r)) :
    Γ ⊢[PRAAx] lt (T*j) (T*i+two*S) := by
  let d := rawDen r
  let v := re (rawGaussian r)
  let C := d*A+S*v.neg
  let Z := d*(S*anchor J)+S*v.pos
  have affine (k : PTm n) : Γ ⊢[PRAAx] realGapNumerator J (A+k) S r ≐ ad (d*k+C) Z :=
    ad_congr (by unfold C d; ipra_ring) (.eqRefl _)
  exact affine_gap_span i j d C Z S T
    (lt_congr (congrMul (.eqRefl T) (affine i)) (one_mul _) hi)
    (lt_congr (congrMul (.eqRefl T) (affine j)) (one_mul _) hj)

theorem real_gap_span (J R i j r T : PTm n)
    (hi : Γ ⊢[PRAAx] lt (T*realGapNumerator J (quadratureCount R+num 7*i) (num 4*quadratureCount R) r)
      (one*rootGapDenominator (num 4*quadratureCount R) r))
    (hj : Γ ⊢[PRAAx] lt (T*realGapNumerator J (quadratureCount R+num 7*j) (num 4*quadratureCount R) r)
      (one*rootGapDenominator (num 4*quadratureCount R) r)) :
    Γ ⊢[PRAAx] lt (T*(num 7*j)) (T*(num 7*i)+two*(num 4*quadratureCount R)) :=
  real_affine_gap_span J (quadratureCount R) (num 4*quadratureCount R) (num 7*i) (num 7*j) r T hi hj

/-- The large samples of one root and one sign span a short interval
of height marks, even when their quadrature indices differ. -/
theorem pole_large_height_span (J R b c i j r T : PTm n) (top : Bool)
    (hT : Γ ⊢[PRAAx] le one T)
    (hb : Γ ⊢[PRAAx] lt (valueRounding R*T) (poleAt J R b i r top))
    (hc : Γ ⊢[PRAAx] lt (valueRounding R*T) (poleAt J R c j r top)) :
    Γ ⊢[PRAAx] lt (T*c) (T*b+two*reportHeightDivisions R) :=
  height_gap_span J R b c r T top
    (pole_large_gaps J R b i r T top hT hb).andE₁ (pole_large_gaps J R c j r T top hT hc).andE₁

/-- The same large samples span a short interval in the real direction.
The coefficients are the exact native grid numerator and denominator. -/
theorem pole_large_real_span (J R b c i j r T : PTm n) (top : Bool)
    (hT : Γ ⊢[PRAAx] le one T)
    (hi : Γ ⊢[PRAAx] lt (valueRounding R*T) (poleAt J R b i r top))
    (hj : Γ ⊢[PRAAx] lt (valueRounding R*T) (poleAt J R c j r top)) :
    Γ ⊢[PRAAx] lt (T*(num 7*j)) (T*(num 7*i)+two*(num 4*quadratureCount R)) :=
  real_gap_span J R i j r T
    (pole_large_gaps J R b i r T top hT hi).andE₂ (pole_large_gaps J R c j r T top hT hj).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostBoxes
