import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftForbiddenAbscissa
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostBoxCount

/-!
# Rounded pole samples for the original two signed unit bins

The abscissae use the prescribed left selection grid. The ordinates
subdivide the signed unit bin at the report height clock. On a lower bin
the reflected samples are right endpoints in the original orientation.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open GaussianRationalMetric (qsub subst_qsub)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RetainedHorizontalContourClearance (rootGapDenominator factor_lower)
open RetainedVerticalContourClearance (realGapNumerator factor_real_lower subst_realGapNumerator)
open RetainedContourGuardScaling (real_gap_scale scale_clearance)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalForbiddenHeight (signedGap subst_reportHeightDivisions subst_safetyDenominator)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedHorizontalCostSample
  (roundedNumerator subst_roundedNumerator rounded_numerator_le_of_lower rounded_cost_error)
open RetainedHorizontalCostBoxCount (heightBit subst_valueRounding)
open RetainedHorizontalCostGridBounds (mesh_positive scale_signed_gap)
open RetainedLeftForbiddenAbscissa (bandBit band_bit_one_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The centered rational point on the signed bin with absolute index j. -/
def gridPoint (J j R N a i : PTm n) (top : Bool) : PTm n :=
  let Q := reportHeightDivisions R
  let F := num 8*N
  let U := F*(j*Q+i)
  centered J ((two*N+a)*Q) (F*Q) (if top then U else zero) (if top then zero else U)

@[simp] theorem subst_gridPoint {m : ℕ} (σ : Fin n → PTm m) (J j R N a i : PTm n) (top : Bool) :
    Syn.subst σ (gridPoint J j R N a i top) =
      gridPoint (Syn.subst σ J) (Syn.subst σ j) (Syn.subst σ R) (Syn.subst σ N)
        (Syn.subst σ a) (Syn.subst σ i) top := by
  cases top <;> simp only [gridPoint, Bool.false_eq_true, if_false, if_true, subst_centered,
    subst_reportHeightDivisions, PTm.subst_add, PTm.subst_mul, PTm.subst_num, two, PTm.subst_succ, PTm.subst_zero]

def poleAt (J j R N a i r : PTm n) (top : Bool) : PTm n :=
  roundedNumerator (valueRounding R) (safetyDenominator R) (qsub (gridPoint J j R N a i top) r)

ipra_subst poleAt [subst_valueRounding, subst_safetyDenominator, subst_roundedNumerator, subst_gridPoint, subst_qsub]

theorem pole_large_gaps (J j R N a i r T : PTm n) (top : Bool)
    (posN : Γ ⊢[PRAAx] le one N) (posT : Γ ⊢[PRAAx] le one T)
    (large : Γ ⊢[PRAAx] lt (valueRounding R*T) (poleAt J j R N a i r top)) :
    Γ ⊢[PRAAx] (lt (T*realGapNumerator J (two*N+a) (num 8*N) r)
      (one*rootGapDenominator (num 8*N) r)) ⋏
      (lt (T*signedGap j R i r top) (one*rootGapDenominator (reportHeightDivisions R) r)) := by
  let Q := reportHeightDivisions R
  let F := num 8*N
  let X := two*N+a
  let U := F*(j*Q+i)
  let s := if top then U else zero
  let t := if top then zero else U
  let W := valueRounding R
  let u := W*T
  have hS : Γ ⊢[PRAAx] le one (F*Q) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 7)) posN) (mesh_positive R)
  have pay : Γ ⊢[PRAAx] le (W*T) (u*one) :=
    le_congr (.eqRefl _) (Common.mul_one_right u).eqSymm (le_refl _)
  refine .andI ?_ ?_
  · refine .orE (lt_or_le (T*realGapNumerator J X F r) (one*rootGapDenominator F r)) Prf.hyp0 ?_
    let Δ := le (one*rootGapDenominator F r) (T*realGapNumerator J X F r) :: Γ
    have scaled := scale_clearance (Γ := Δ) Q F r one T _ _ (real_gap_scale Q J X F r) Prf.hyp0
    have switch := mul_comm (Γ := Δ) Q F
    have eqL : Δ ⊢[PRAAx] one*rootGapDenominator (Q*F) r ≐ one*rootGapDenominator (F*Q) r :=
      congrMul (.eqRefl _) (congrMul switch (.eqRefl _))
    have eqR : Δ ⊢[PRAAx] T*realGapNumerator J (Q*X) (Q*F) r ≐
        T*realGapNumerator J (X*Q) (F*Q) r := by
      apply congrMul (.eqRefl T)
      ipra_congr (realGapNumerator (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl J, mul_comm Q X, switch, .eqRefl r] using [subst_realGapNumerator]
    have gap := le_congr eqL eqR scaled
    have lower := factor_real_lower J (X*Q) (F*Q) s t r one T hS.wk posT.wk gap
    exact le_lt_absurd _ (rounded_numerator_le_of_lower W (safetyDenominator R) _ u one T posT.wk lower pay.wk)
      large.wk
  · refine .orE (lt_or_le (T*signedGap j R i r top) (one*rootGapDenominator Q r)) Prf.hyp0 ?_
    let Δ := le (one*rootGapDenominator Q r) (T*signedGap j R i r top) :: Γ
    have gap := scale_clearance (Γ := Δ) F Q r one T _ _ (scale_signed_gap F j R i r top) Prf.hyp0
    have lower := factor_lower J (X*Q) (F*Q) s t r one T hS.wk posT.wk gap
    exact le_lt_absurd _ (rounded_numerator_le_of_lower W (safetyDenominator R) _ u one T posT.wk lower pay.wk)
      large.wk

def largeBit (J j R N a i r T : PTm n) (top : Bool) : PTm n :=
  ltBit (valueRounding R*T) (poleAt J j R N a i r top)

ipra_subst largeBit [subst_ltBit, subst_valueRounding, subst_poleAt]

theorem large_bit_cases (J j R N a i r T : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] (largeBit J j R N a i r T top ≐ zero) ⋎ (largeBit J j R N a i r T top ≐ one) :=
  lt_bit_cases _ _

theorem large_bit_one_iff (J j R N a i r T : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] Fm.iff (largeBit J j R N a i r T top ≐ one)
      (lt (valueRounding R*T) (poleAt J j R N a i r top)) :=
  lt_bit_one_iff _ _

/-- A large rounded pole sample can only occur when both exact native
coordinate tests accept it. -/
theorem pole_large_bits (J j R N a i r T : PTm n) (top : Bool)
    (posN : Γ ⊢[PRAAx] le one N) (posT : Γ ⊢[PRAAx] le one T)
    (large : Γ ⊢[PRAAx] lt (valueRounding R*T) (poleAt J j R N a i r top)) :
    Γ ⊢[PRAAx] (bandBit J N r T a ≐ one) ⋏ (heightBit j R r T i top ≐ one) := by
  have gaps := pole_large_gaps J j R N a i r T top posN posT large
  exact .andI ((band_bit_one_iff J N r T a).iffMpr gaps.andE₁)
    ((lt_bit_one_iff _ _).iffMpr gaps.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleGrid
