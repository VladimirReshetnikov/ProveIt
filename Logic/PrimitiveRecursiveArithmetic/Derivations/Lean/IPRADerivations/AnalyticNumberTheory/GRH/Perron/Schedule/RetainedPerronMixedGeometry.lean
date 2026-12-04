import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronMixedPayments
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronOuterSideCaps

/-! Natural-number guards for the scheduled Perron geometry and precision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMixedGeometry

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open RetainedPerronMixedPayments (closingHeight closingWindingIndex coefficientCap heightScale precisionCost)
open RetainedPerronOuterSideCaps (outerSideRadius)
open RetainedPerronUniformNumeratorBound (sidePrecision)
open RetainedPrimePowerEulerName (shell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem closing_geometry_guards (b s v : PTm n) :
    Γ ⊢[PRAAx] le two (closingHeight b s v) ⋏ le one (closingWindingIndex s v) := by
  let X := dyadic (shell s)
  have hs : Γ ⊢[PRAAx] le one (shell s) :=
    le_trans (Common.one_le_succ (num 4)) (le_add_left (num 5) s)
  have hX : Γ ⊢[PRAAx] le two X :=
    le_congr (pw_numeral 2 1) (.eqRefl _)
      (unit_monotone (Common.one_le_two_mul (shell s) hs))
  have bit : Γ ⊢[PRAAx] le one (binaryLength X) := (lt_or_le zero (binaryLength X)).orE Prf.hyp0 (by
    have eq : (le (binaryLength X) zero :: Γ) ⊢[PRAAx] binaryLength X ≐ zero :=
      le_antisymm Prf.hyp0 (zero_le (binaryLength X))
    have toOne := (congrAp2 powF eq (.eqRefl two)).eqTrans (pw_zero two)
    exact not_succ_le_self one _ (le_trans hX.wk
      (le_congr (.eqRefl _) toOne (binary_length_correct X).andE₁)))
  have hL : Γ ⊢[PRAAx] le one (coefficientCap s) :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul (Common.one_le_succ (num 64)) bit)
  have hheight : Γ ⊢[PRAAx] le two (heightScale b v) := le_add_left two _
  exact .andI
    (le_congr (Common.mul_one_right two) (.eqRefl _) (Common.mul_le_mul hheight hL))
    (Common.one_le_succ _)

theorem cutoff_log_bounds (s y h N : PTm n)
    (hX : Γ ⊢[PRAAx] le (y+h) (dyadic (shell s)))
    (hN : Γ ⊢[PRAAx] le N (dyadic (shell s))) :
    let G := two*shell s
    Γ ⊢[PRAAx] le y (unit G) ⋏ le (y+h) (unit G) ⋏ le N (unit G) :=
  .andI (le_trans (le_add_right y h) hX) (.andI hX hN)

theorem closing_radius_covers_window (M H : PTm n) :
    Γ ⊢[PRAAx] le (H+two) (outerSideRadius M H) :=
  le_of_eq_add (d := M+num 4) (by dsimp only [outerSideRadius]; ipra_ring)

private def sideCost (s M H : PTm n) : PTm n :=
  num 12*pw (num 3) ((two*shell s)*outerSideRadius M H)+num 46

/-- Pay the mixed aggregate at its phase height bound and the outer-side
disk at the selected closing width. -/
def closingPrecisionAtHeight (b s v H Mh : PTm n) : PTm n :=
  let M := closingHeight b s v
  succ (binaryLength (precisionCost s b Mh v+sideCost s M H))

/-- The original common precision for equal side and phase heights. -/
def closingPrecision (b s v H : PTm n) : PTm n :=
  closingPrecisionAtHeight b s v H (closingHeight b s v)

private theorem length_of_paid {a p : PTm n} (pay : Γ ⊢[PRAAx] le a (unit p)) :
    Γ ⊢[PRAAx] le (binaryLength a) p :=
  (lt_or_le p (binaryLength a)).orE
    (.botE _ (.impE (binary_length_minimal a p Prf.hyp0) pay.wk)) Prf.hyp0

theorem closing_precision_at_height_guards (b s v H Mh : PTm n) :
    let M := closingHeight b s v
    let G := two*shell s
    let V := outerSideRadius M H
    let p := closingPrecisionAtHeight b s v H Mh
    Γ ⊢[PRAAx] le one p ⋏ le (binaryLength (precisionCost s b Mh v)) p ⋏
      le (sidePrecision G V) p ⋏ le (num 12*pw (num 3) (G*V)+num 46) (unit p) := by
  let M := closingHeight b s v
  let C := precisionCost s b Mh v
  let D := sideCost s M H
  have total : Γ ⊢[PRAAx] le (C+D) (unit (closingPrecisionAtHeight b s v H Mh)) :=
    le_trans (binary_length_correct (C+D)).andE₁ (unit_monotone (le_succ_self _))
  have budget := le_trans (le_add_right C D) total
  have side := le_trans (le_add_left D C) total
  exact .andI (Common.one_le_succ _) (.andI (length_of_paid budget)
    (.andI (length_of_paid side) side))

theorem closing_precision_guards (b s v H : PTm n) :
    let M := closingHeight b s v
    let G := two*shell s
    let V := outerSideRadius M H
    let p := closingPrecision b s v H
    Γ ⊢[PRAAx] le one p ⋏ le (binaryLength (precisionCost s b M v)) p ⋏
      le (sidePrecision G V) p ⋏ le (num 12*pw (num 3) (G*V)+num 46) (unit p) :=
  closing_precision_at_height_guards b s v H (closingHeight b s v)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMixedGeometry
