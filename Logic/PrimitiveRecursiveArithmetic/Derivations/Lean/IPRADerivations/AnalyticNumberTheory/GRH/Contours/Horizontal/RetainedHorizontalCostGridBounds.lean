import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostSample
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalPassingMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalForbiddenHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourGuardScaling

/-!
# Coordinate bounds on the original horizontal quadrature grid

The same returned root and the same rounded numerator occur in the
actual report. Each of the two cleared coordinate gaps, on its own,
can certify an upper bound for that numerator.
-/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostGridBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (qsub)
open GaussianRationalLowerBounds (lower)
open RetainedHorizontalContourClearance (rootGapDenominator rootGapNumerator subst_rootGapNumerator factor_lower)
open RetainedVerticalContourClearance (realGapNumerator factor_real_lower)
open RetainedContourGuardScaling (height_gap_scale real_gap_scale scale_clearance)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalForbiddenHeight (radiusSteps signedGap height_divisions_factor)
open RetainedHorizontalPassingMark (quadratureCount valueRounding)
open RetainedHorizontalCostSample (reportPoint roundedNumerator rounded_numerator_le_of_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two exact grid clocks coincide numerically inside iPRA. -/
theorem quadrature_count_eq_height_divisions (R : PTm n) :
    Γ ⊢[PRAAx] quadratureCount R ≐ reportHeightDivisions R := by
  have e : Γ ⊢[PRAAx] quadratureCount R ≐ safetyDenominator R*radiusSteps R := by
    unfold quadratureCount valueRounding safetyDenominator radiusSteps
    ipra_ring
  exact e.eqTrans (height_divisions_factor R).eqSymm

theorem mesh_positive (R : PTm n) : Γ ⊢[PRAAx] le one (reportHeightDivisions R) := by
  have c : Γ ⊢[PRAAx] le one (num 1024 : PTm n) := Common.one_le_succ (num 1023)
  have w := Common.one_le_succ (Γ := Γ) (length R)
  have g : Γ ⊢[PRAAx] le one (safetyDenominator R) := positive_product _ _ c w
  have k : Γ ⊢[PRAAx] le one (radiusSteps R) := positive_product _ _ g w
  exact le_congr (.eqRefl _) (height_divisions_factor R).eqSymm (positive_product _ _ g k)

theorem scale_signed_gap (F J R b r : PTm n) (top : Bool) :
    let M := reportHeightDivisions R
    let U := J*M+b
    Γ ⊢[PRAAx] rootGapNumerator (F*M) (if top then F*U else zero) (if top then zero else F*U) r ≐
      F*signedGap J R b r top := by
  intro M U
  have left : Γ ⊢[PRAAx] (if top then F*U else zero) ≐ F*(if top then U else zero) := by
    cases top
    · exact (mul_zero F).eqSymm
    · exact .eqRefl _
  have right : Γ ⊢[PRAAx] (if top then zero else F*U) ≐ F*(if top then zero else U) := by
    cases top
    · exact .eqRefl _
    · exact (mul_zero F).eqSymm
  have eq : Γ ⊢[PRAAx] rootGapNumerator (F*M) (if top then F*U else zero) (if top then zero else F*U) r ≐
      rootGapNumerator (F*M) (F*(if top then U else zero)) (F*(if top then zero else U)) r := by
    ipra_congr (rootGapNumerator (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, left, right, .eqRefl _] using [subst_rootGapNumerator]
  exact eq.eqTrans (height_gap_scale F M _ _ r)

/-- Test the height gap at its native denominator, independent of the
quadrature index along this horizontal segment. -/
theorem report_pole_le_of_height_gap (J R b i r u A B : PTm n) (top : Bool)
    (hB : Γ ⊢[PRAAx] le one B) (pay : Γ ⊢[PRAAx] le (valueRounding R*B) (u*A))
    (gap : Γ ⊢[PRAAx] le (A*rootGapDenominator (reportHeightDivisions R) r) (B*signedGap J R b r top)) :
    Γ ⊢[PRAAx] le (roundedNumerator (valueRounding R) (safetyDenominator R)
      (qsub (reportPoint J R b (quadratureCount R) i top) r)) u := by
  let M := reportHeightDivisions R
  let Q := quadratureCount R
  let F := num 4*Q
  let U := F*(J*M+b)
  let x := (Q+num 7*i)*M
  have hQ : Γ ⊢[PRAAx] le one Q :=
    le_congr (.eqRefl _) (quadrature_count_eq_height_divisions R).eqSymm (mesh_positive R)
  have four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ (num 3)
  have hS : Γ ⊢[PRAAx] le one (F*M) := positive_product _ _ (positive_product _ _ four hQ) (mesh_positive R)
  have gap' := scale_clearance F M r A B _ _ (scale_signed_gap F J R b r top) gap
  have h := factor_lower J x (F*M) (if top then U else zero) (if top then zero else U) r A B hS hB gap'
  exact rounded_numerator_le_of_lower _ _ _ u A B hB h pay

/-- Test the real gap at its native quadrature denominator, independent
of the mark giving the segment's height. -/
theorem report_pole_le_of_real_gap (J R b i r u A B : PTm n) (top : Bool)
    (hB : Γ ⊢[PRAAx] le one B) (pay : Γ ⊢[PRAAx] le (valueRounding R*B) (u*A))
    (gap : Γ ⊢[PRAAx] le (A*rootGapDenominator (num 4*quadratureCount R) r)
      (B*realGapNumerator J (quadratureCount R+num 7*i) (num 4*quadratureCount R) r)) :
    Γ ⊢[PRAAx] le (roundedNumerator (valueRounding R) (safetyDenominator R)
      (qsub (reportPoint J R b (quadratureCount R) i top) r)) u := by
  let M := reportHeightDivisions R
  let Q := quadratureCount R
  let F := num 4*Q
  let X := Q+num 7*i
  let U := F*(J*M+b)
  have hQ : Γ ⊢[PRAAx] le one Q :=
    le_congr (.eqRefl _) (quadrature_count_eq_height_divisions R).eqSymm (mesh_positive R)
  have four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ (num 3)
  have hS : Γ ⊢[PRAAx] le one (F*M) := positive_product _ _ (positive_product _ _ four hQ) (mesh_positive R)
  have scaled := scale_clearance M F r A B _ _ (real_gap_scale M J X F r) gap
  have eS := mul_comm (Γ := Γ) F M
  have eX := mul_comm (Γ := Γ) X M
  have eqD : Γ ⊢[PRAAx] rootGapDenominator (F*M) r ≐ rootGapDenominator (M*F) r :=
    congrMul eS (.eqRefl _)
  have eqN : Γ ⊢[PRAAx] realGapNumerator J (X*M) (F*M) r ≐ realGapNumerator J (M*X) (M*F) r := by
    ipra_congr (realGapNumerator (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl _, eX, eS, .eqRefl _] using [RetainedVerticalContourClearance.subst_realGapNumerator]
  have gap' := le_congr (congrMul (.eqRefl A) eqD).eqSymm (congrMul (.eqRefl B) eqN).eqSymm scaled
  have h := factor_real_lower J (X*M) (F*M) (if top then U else zero) (if top then zero else U) r A B hS hB gap'
  exact rounded_numerator_le_of_lower _ _ _ u A B hB h pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostGridBounds
