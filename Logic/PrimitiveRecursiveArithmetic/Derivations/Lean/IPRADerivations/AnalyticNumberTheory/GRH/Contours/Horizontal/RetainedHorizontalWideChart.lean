import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostDiskMask
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeBudget
import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation

/-! # Geometry and evaluation on the original 63/32 horizontal disk -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalWideChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ComplexLogarithmRemainder (code normSq normSq_code)
open GaussianRationalHorner (qadd qmul evaluate ofGaussian_represents)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalTravelScaling (radius)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open GaussianRationalTranslation (translated translated_length translation_evaluation)
open RetainedHorizontalCostDiskMask (center)
open RetainedHorizontalContourGeometry (centered)
open RetainedTaylorDegreeBudget (innerNumerator blockSize radius_numerators)
open QuarticTaylorBudgets (anchor_eq_square anchor_at_least_1024)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diskRadius : PTm n := radius (num 63) (num 32)

def atPoint (J w : PTm n) (top : Bool) : PTm n :=
  qadd (center J top) (qmul diskRadius w)

def chart (C N J : PTm n) (top : Bool) : PTm n :=
  dilated (translated C N (center J top)) N diskRadius

/-- The absolute bin index determines height, while the original Taylor
anchor is fixed by the full report. -/
def binCenter (J j : PTm n) (top : Bool) : PTm n :=
  let Y := two*j+one
  centered J (num 4) two (if top then Y else zero) (if top then zero else Y)

def binAtPoint (J j w : PTm n) (top : Bool) : PTm n :=
  qadd (binCenter J j top) (qmul diskRadius w)

def binChart (C N J j : PTm n) (top : Bool) : PTm n :=
  dilated (translated C N (binCenter J j top)) N diskRadius

@[simp] theorem subst_binCenter {m : ℕ} (σ : Fin n → PTm m) (J j : PTm n) (top : Bool) :
    Syn.subst σ (binCenter J j top) = binCenter (Syn.subst σ J) (Syn.subst σ j) top := by
  cases top <;> simp [binCenter,two,one]

@[simp] private theorem subst_bin_radius {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (diskRadius : PTm n) = diskRadius := by
  simp [diskRadius, GaussianRationalTravelScaling.radius, GaussianDominantPairAlgebra.radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator]

ipra_subst binAtPoint [subst_binCenter, subst_bin_radius]
ipra_subst binChart [subst_binCenter, subst_bin_radius, GaussianRationalPolynomialDilation.subst_dilated,
  GaussianRationalTranslation.subst_translated]

theorem bin_chart_value (C N J j w : PTm n) (top : Bool) (hC : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] evaluate (binChart C N J j top) w ≐ evaluate C (binAtPoint J j w top) :=
  (dilation_evaluation _ N diskRadius w (translated_length C N (binCenter J j top))).eqTrans
    (translation_evaluation C N (binCenter J j top) (qmul diskRadius w) hC)

theorem chart_length (C N J : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] length (chart C N J top) ≐ succ N := dilated_length _ _ _

/-- Evaluation of the translated and dilated table is the original
centered evaluation at the exact affine query. -/
theorem chart_value (C N J w : PTm n) (top : Bool) (hC : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] evaluate (chart C N J top) w ≐ evaluate C (atPoint J w top) :=
  (dilation_evaluation (translated C N (center J top)) N diskRadius w (translated_length C N (center J top))).eqTrans
    (translation_evaluation C N (center J top) (qmul diskRadius w) hC)

private theorem anchor_at_least_two (J : PTm n) : Γ ⊢[PRAAx] le two (anchor J) :=
  le_trans (le_of_eq_add (d := num 1022) (by ipra_ring)) (anchor_at_least_1024 J)

/-- The original disk center has at least the extra 1/64 of room
needed beyond the radius 63/32. -/
theorem bin_center_radius (J j : PTm n) (top : Bool) (hj : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] bounded (binCenter J j top) (num 128*monus (anchor J) two+num 2) (num 128) := by
  let A := anchor J
  let X := monus A two
  let Y := two*j+one
  let K := J+num 12
  let Z := code (⟨num 4,two*A⟩ : ZT n)
    (⟨if top then Y else zero,if top then zero else Y⟩ : ZT n)
  have hx : Γ ⊢[PRAAx] A ≐ two+X := eq_add_of_le (anchor_at_least_two J)
  have k : Γ ⊢[PRAAx] le one K := le_trans (Common.one_le_succ (num 11)) (le_add_left (num 12) J)
  have kk := Common.one_le_mul (Γ := Γ) K K k k
  have y : Γ ⊢[PRAAx] le Y (two*K) :=
    le_trans (add_le_add_right one (mul_le_mul_left two hj))
      (le_of_eq_add (d := num 23) (by unfold K; ipra_ring))
  have yy := Common.mul_le_mul y y
  have small : Γ ⊢[PRAAx] le (num 8*(Y*Y)) X := by
    have eA := natEq (anchor_eq_square (Γ := Γ) J)
    have eX := natEq hx
    change Groth.ι (LeanProofs.IPRA.Q.mk Γ A) =
      Groth.ι (LeanProofs.IPRA.Q.mk Γ (num 1024*(K*K))) at eA
    try ipra_simps
    ipra_le 8*sl yy + 2*sl kk + 990*sl (zero_le (K*K)) using
      linear_combination eA - eX
  have hz : Γ ⊢[PRAAx] normSq Z ≐ (two*X)*(two*X)+Y*Y := by
    have eX := natEq hx
    apply deriveNat
    cases top <;> simp only [Z, normSq_code, Bool.false_eq_true, if_true, if_false, ZT.toZ]
    all_goals
      try ipra_simps
      rw [eX]
      ring
  apply bounded_of_cleared _ Z two _ _ Common.one_le_two (Common.one_le_succ (num 127))
    (ofGaussian_represents _ _ Common.one_le_two)
  change Γ ⊢[PRAAx] le ((num 128*num 128)*normSq Z) (((num 128*X+num 2)*(num 128*X+num 2))*(two*two))
  have ez := natEq hz
  ipra_le 2048*sl small + 16*sl (zero_le one) using
    try ipra_simps
    rw [ez]
    try ipra_simps
    ring

theorem center_radius (J : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] bounded (center J top) (num 128*monus (anchor J) two+num 2) (num 128) :=
  bin_center_radius J J top (le_refl J)

/-- Every live signed bin disk stays within the original inner Taylor
radius of the full report. -/
theorem bin_query_inside (J j w : PTm n) (top : Bool) (hj : Γ ⊢[PRAAx] le j J)
    (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (binAtPoint J j w top) (innerNumerator J) (num 128) := by
  let A := anchor J
  let X := monus A two
  let V := qmul diskRadius w
  have h32 : Γ ⊢[PRAAx] le one (num 32 : PTm n) := Common.one_le_succ (num 31)
  have h128 : Γ ⊢[PRAAx] le one (num 128 : PTm n) := Common.one_le_succ (num 127)
  have r : Γ ⊢[PRAAx] bounded V (num 63) (num 32) :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _)
      (bounded_product _ _ _ _ _ _ h32 (le_refl one) (radius_bounded _ _ h32) hw)
  have r' : Γ ⊢[PRAAx] bounded V (num 252) (num 128) :=
    bounded_radius_mono _ _ _ _ _ h32 h128 (le_of_eq_add (d := zero) (by ipra_ring)) r
  have hx : Γ ⊢[PRAAx] A ≐ two+X := eq_add_of_le (anchor_at_least_two J)
  have block : Γ ⊢[PRAAx] blockSize J ≐ num 128*A :=
    congrMul (pw_numeral 2 7) (.eqRefl _)
  have scale : Γ ⊢[PRAAx] num 128*X+num 2+num 252 ≐ innerNumerator J := by
    have eX := natEq hx
    have eB := natEq block
    have paid := natEq (Γ := Γ) (radius_numerators J).andE₂.andE₂
    change Groth.ι (LeanProofs.IPRA.Q.mk Γ (blockSize J)) =
      Groth.ι (LeanProofs.IPRA.Q.mk Γ (succ (succ (innerNumerator J)))) at paid
    apply deriveNat
    try ipra_simps
    linear_combination paid-eB-128*eX
  exact bound_congr (.eqRefl _) scale (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ h128 (bin_center_radius J j top hj) r')

theorem query_inside (J w : PTm n) (top : Bool) (hw : Γ ⊢[PRAAx] bounded w one one) :
    Γ ⊢[PRAAx] bounded (atPoint J w top) (innerNumerator J) (num 128) :=
  bin_query_inside J J w top (le_refl J) hw

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalWideChart
