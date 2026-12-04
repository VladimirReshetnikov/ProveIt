import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronExteriorWinding
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedSignedGaussianResidual

/-! Explicit degree and cofinal refinement bounds for the two prescribed
scalar Perron winding computations. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronWindingSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qzero evaluate)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalSyntheticDivision (qone)
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open RetainedSignedGaussianResidual (integerCap integer_cap_bounded)
open RetainedRotatedPoleTolerance (minDegree minMesh)
open RetainedExteriorPoleTolerance (perimeterBound)
open RetainedPerronWindingGeometry (closingScale closingPole rightClosingPole)
open RetainedPerronTwoPoleWinding (poleRectangle closingCommonMesh closingHeightCap closingDenominatorCap
  left_closing_two_poles_wind)
open RetainedPerronExteriorWinding (rightCommonMesh rightHeightCap rightDenominatorCap
  right_closing_two_poles_no_wind)
open CharacterMachinFullTurnName (fullTurnName)
open QuarticTaylorBudgets (strictBinaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueCap (C : PTm n) : PTm n :=
  integerCap (evaluate C qzero)+integerCap (qnegative (evaluate C (qnegative qone)))

private theorem residue_bounds (C : PTm n) :
    Γ ⊢[PRAAx] bounded (evaluate C qzero) (residueCap C) one ⋏
      bounded (qnegative (evaluate C (qnegative qone))) (residueCap C) one :=
  .andI (bounded_radius_mono_one (le_add_right _ _) (integer_cap_bounded _))
    (bounded_radius_mono_one (le_add_left _ _) (integer_cap_bounded _))

private def refinementFloor (H Q Rheight B T : PTm n) : PTm n :=
  let P := perimeterBound Rheight
  succ (minMesh (minDegree H Q P B T) P B T+num 36*B*T)

/-- Any refinement above this bound pays the two left-closing pole folds. -/
def leftRefinementFloor (C J M U Rheight T : PTm n) : PTm n :=
  refinementFloor (closingHeightCap J M U) (closingDenominatorCap J M U) Rheight (residueCap C) T

/-- Any refinement above this bound pays the two exterior pole folds. -/
def rightRefinementFloor (C J M U Rheight T : PTm n) : PTm n :=
  refinementFloor (rightHeightCap J M U) (rightDenominatorCap J M U) Rheight (residueCap C) T

def turnClock (C T : PTm n) : PTm n := strictBinaryLength (num 30*residueCap C*T)

private theorem refinement_payment (H Q Rheight B T F : PTm n)
    (hF : Γ ⊢[PRAAx] le (refinementFloor H Q Rheight B T) F) :
    let P := perimeterBound Rheight
    Γ ⊢[PRAAx] le one F ⋏ (le (minMesh (minDegree H Q P B T) P B T) F ⋏ le (num 36*B*T) F) := by
  let P := perimeterBound Rheight
  let X := minMesh (minDegree H Q P B T) P B T
  let Y := num 36*B*T
  have rise : Γ ⊢[PRAAx] le (X+Y) F := le_trans (le_succ_self (X+Y)) hF
  exact .andI (le_trans (Common.one_le_succ (X+Y)) hF)
    (.andI (le_trans (le_add_right X Y) rise) (le_trans (le_add_left Y X) rise))

private theorem turn_payment (C T t : PTm n) (ht : Γ ⊢[PRAAx] le (turnClock C T) t) :
    Γ ⊢[PRAAx] le (num 30*residueCap C*T) (unit t) := by
  let B := num 30*residueCap C*T
  have size : Γ ⊢[PRAAx] le B (unit (turnClock C T)) :=
    le_trans (le_trans (Common.le_add_monus B one) (add_le_add_right _ Common.one_le_two))
      (GaussianRootSchedule.binary_length_correct _).andE₁
  exact le_trans size (pw_le_pw_exp Common.one_le_two ht)

/-- Interior winding for the two exact residues, with explicit
cofinal refinement and full-turn phase clocks. -/
theorem left_winding_paid (C J M U Rheight F t z T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hU : Γ ⊢[PRAAx] le one U)
    (hbox : Γ ⊢[PRAAx] le U (closingScale M*Rheight)) (hT : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] le (leftRefinementFloor C J M U Rheight T) F)
    (ht : Γ ⊢[PRAAx] le (turnClock C T) t) :
    let S := closingScale M
    let A := closingCommonMesh J M U F
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*S) (A*S) (A*U) (closingPole J M U true) a)
        (poleRectangle J (A*S) (A*S) (A*U) (closingPole J M U false) b))
      (qmul (qadd a b) (ap2 fullTurnName t z)) (num 10) T := by
  let P := minDegree (closingHeightCap J M U) (closingDenominatorCap J M U)
    (perimeterBound Rheight) (residueCap C) T
  have pays := refinement_payment _ _ _ _ _ _ hf
  have caps := residue_bounds (Γ := Γ) C
  exact left_closing_two_poles_wind C J M U Rheight F (residueCap C) one P t z T
    hM hU hbox pays.andE₁ (le_refl one) hT caps.andE₁ caps.andE₂ (le_refl P)
    pays.andE₂.andE₁ pays.andE₂.andE₂ (turn_payment C T t ht)

/-- Exterior winding for the two exact residues at every refinement
above the computed floor. -/
theorem right_winding_paid (C J M U Rheight F T : PTm n)
    (hM : Γ ⊢[PRAAx] le two M) (hbox : Γ ⊢[PRAAx] le U (M*Rheight)) (hT : Γ ⊢[PRAAx] le one T)
    (hf : Γ ⊢[PRAAx] le (rightRefinementFloor C J M U Rheight T) F) :
    let A := rightCommonMesh J M U F
    let a := evaluate C qzero
    let b := qnegative (evaluate C (qnegative qone))
    Γ ⊢[PRAAx] distanceBounded
      (qadd (poleRectangle J (A*M) (A*(M+two)) (A*U) (rightClosingPole J M U true) a)
        (poleRectangle J (A*M) (A*(M+two)) (A*U) (rightClosingPole J M U false) b))
      qzero two T := by
  let P := minDegree (rightHeightCap J M U) (rightDenominatorCap J M U)
    (perimeterBound Rheight) (residueCap C) T
  have pays := refinement_payment _ _ _ _ _ _ hf
  have caps := residue_bounds (Γ := Γ) C
  exact right_closing_two_poles_no_wind C J M U Rheight F (residueCap C) one P T
    hM hbox pays.andE₁ (le_refl one) hT caps.andE₁ caps.andE₂ (le_refl P) pays.andE₂.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronWindingSchedule
