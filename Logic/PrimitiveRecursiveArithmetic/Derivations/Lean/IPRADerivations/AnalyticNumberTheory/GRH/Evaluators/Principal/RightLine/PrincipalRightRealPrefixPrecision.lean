import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRealPrefixDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerCutoffClock

/-! An explicit precision schedule for the derivative of a fixed principal prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealPrefixPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRightEulerCutoff (cutoffDerivative)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightRealPrefixDifference (real_prefix_forward)
open PrincipalRightRealWeightDifference (weightFloor)
open PrincipalTaylorCommonRowError (rawHead)
open RetainedEulerCutoffClock (cutoffClock clock_accepts_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cutoff stays fixed while the step and clocks are chosen
for the requested error. -/
theorem real_prefix_at_precision (q S tpos tneg den r e : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hden : Γ ⊢[PRAAx] le one den) :
    let X := succ r
    let W := unit (binaryLength X)
    let D := num 16*(W*W*unit e)
    let T := S*D
    let p := binaryLength (num 32*(D*D))
    let K := cutoffClock X (weightFloor p S D) p tpos tneg den
    Γ ⊢[PRAAx] distanceBounded
      (adjacentQuotient (rawHead X q K p two one tpos tneg den)
        (rawHead X q K p (two*T+S) T tpos tneg den) D)
      (qnegative (cutoffDerivative q p K p tpos tneg den X)) one (unit e) := by
  intro X W D T p K
  let B := binaryLength X
  let U := unit e
  let C := W*W*U
  let P := unit p
  let A := num 6*(B*B)*P+num 174*(D*D)*(X*X)
  have hW := unit_positive (Γ := Γ) B
  have hU := unit_positive (Γ := Γ) e
  have hP := unit_positive (Γ := Γ) p
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hC : Γ ⊢[PRAAx] le one C := positive_product _ _ (positive_product _ _ hW hW) hU
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ h16 hC
  have hBW : Γ ⊢[PRAAx] le B W := le_trans (le_succ_self B) (RationalClosure.succ_le_two_pow B)
  have hWD : Γ ⊢[PRAAx] le W D :=
    le_congr ((mul_comm W one).eqTrans (one_mul W)) (by dsimp only [D,C,U]; ipra_ring)
      (mul_le_mul_left W (positive_product _ _ h16 (positive_product _ _ hW hU)))
  have hX : Γ ⊢[PRAAx] le X W := (binary_length_correct X).andE₁
  have hXP : Γ ⊢[PRAAx] le (num 32*(D*D)) P := (binary_length_correct _).andE₁
  have h68 : Γ ⊢[PRAAx] le (num 6) (num 8) :=
    le_of_eq_add (d := num 2) (by ipra_ring)
  have h174 : Γ ⊢[PRAAx] le (num 174) (num 256) :=
    le_of_eq_add (d := num 82) (by ipra_ring)
  have first : Γ ⊢[PRAAx] le ((num 6*(B*B)*P)*U) ((num 8*C)*P) :=
    le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring)
      (mul_le_mul_right U (mul_le_mul_right P (Common.mul_le_mul h68 (Common.mul_le_mul hBW hBW))))
  have second : Γ ⊢[PRAAx] le ((num 174*(D*D)*(X*X))*U) ((num 8*C)*P) :=
    le_trans (le_congr (.eqRefl _) (by dsimp only [C]; ipra_ring)
      (mul_le_mul_right U (Common.mul_le_mul (mul_le_mul_right (D*D) h174) (Common.mul_le_mul hX hX))))
      (mul_le_mul_left (num 8*C) hXP)
  have pay : Γ ⊢[PRAAx] le (A*U) (one*(D*P)) :=
    le_congr (by dsimp only [A]; ipra_ring) (by dsimp only [D,C,U]; ipra_ring)
      (Common.add_le_add first second)
  exact distance_radius_mono _ _ A (D*P) one U (positive_product _ _ hD hP) hU pay
    (real_prefix_forward q K p S D B tpos tneg den r hq hS hD hden hX (le_trans hBW hWD)
      (clock_accepts_floor X (weightFloor p S D) p tpos tneg den))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealPrefixPrecision
