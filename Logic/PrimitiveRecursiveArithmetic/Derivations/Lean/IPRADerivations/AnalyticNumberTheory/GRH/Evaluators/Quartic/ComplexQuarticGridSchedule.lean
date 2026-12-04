import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticGridProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorBudgets

/-!
# Compute all original grid parameters in primitive-recursive arithmetic

The grid verifier takes only the modulus parameter, offset denominator,
height and margin denominator. It computes the same real-column indices,
dyadic precision and ordinate width as the standard-model construction.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticGridSchedule

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit formula bounded_reflection)
open ComplexQuarticGridProgram (originalGrid gridData)
open ComplexQuarticCauchyReading (eval_errorConstant)
open ComplexQuarticGridCertificate (centerStage certified_grid_of_margin)
open ComplexQuarticBoxCover (InBox scale first)
open QuarticTaylorBudgets (strictBinaryLength read_strictBinaryLength)
open QuarticCharacterReading (character eval_qchP)
open StandardArithmetic (eval_mul eval_add eval_zero eval_succ eval_two eval_pw)
open TerminalMarkedRankNumerals (prove_eq_at_numerals)

variable {n : ℕ}

private theorem eval_numeral (x : ℕ) (e : Fin n → ℕ) : termValue (num x) e = x := by
  induction x with
  | zero => rfl
  | succ x ih => simp only [num, eval_succ, ih]

private def boxStage (m H D : PTm n) : PTm n := strictBinaryLength (num 16*qchP m*(H+num 4)*D)

private def baseScale (m H D : PTm n) : PTm n :=
  let period := qchP m*pw (pw two (boxStage m H D)) two
  num 16*D*pw period two

private def checkStage (m H D : PTm n) : PTm n :=
  let checkCost := two*qchP m+ComplexQuarticCauchyName.errorConstant m H
  let modelCost := two*qchP m*(H+num 5)
  strictBinaryLength (H+(checkCost+modelCost)*D)

/-- The exact six inputs to the compiled center checks. -/
def schedule (m L H D : PTm n) : Fin 6 → PTm n :=
  let s := baseScale m H D
  ![m, s*(num 16*L), s*(num 8*L+one), H, D, checkStage m H D]

private theorem read_baseScale (m H D : PTm n) (e : Fin n → ℕ) :
    termValue (baseScale m H D) e =
      16*termValue D e*(ComplexQuarticTableReading.periodCutoff (4*termValue m e+1)
        ((Nat.log 2 (16*(4*termValue m e+1)*(termValue H e+4)*termValue D e)).succ))^2 := by
  simp only [baseScale, boxStage, read_strictBinaryLength, eval_mul, eval_add, eval_pw, eval_two,
    eval_numeral, eval_qchP, ComplexQuarticTableReading.periodCutoff]

private theorem read_checkStage (m H D : PTm n) (e : Fin n → ℕ) :
    termValue (checkStage m H D) e = centerStage (termValue m e) (termValue H e) (termValue D e) := by
  simp only [checkStage, read_strictBinaryLength, eval_mul, eval_add, eval_two, eval_numeral, eval_qchP,
    eval_errorConstant]
  rfl

/-- The compiled schedule reads as the original grid without rounding its boundary. -/
theorem read_schedule (m L H D : PTm n) (e : Fin n → ℕ) :
    (fun i => termValue (schedule m L H D i) e) =
      gridData (termValue m e) (termValue L e) (termValue H e) (termValue D e) := by
  funext i
  fin_cases i
  · rfl
  · change termValue (baseScale m H D*(num 16*L)) e = _
    rw [eval_mul, eval_mul, eval_numeral, read_baseScale]
    rfl
  · change termValue (baseScale m H D*(num 8*L+one)) e = _
    rw [eval_mul, eval_add, eval_mul, eval_numeral, read_baseScale]
    rfl
  · rfl
  · rfl
  · exact read_checkStage m H D e

/-- The verifier computes its entire schedule from the four report inputs. -/
def scheduledGridBit (m L H D : PTm n) : PTm n := bit originalGrid (schedule m L H D)

/-- The four-argument primitive-recursive verifier for the original right box. -/
def scheduledGridF : PR 4 := PTm.toPR (scheduledGridBit (var 0) (var 1) (var 2) (var 3))

/-- The actual four-input program has a closed iPRA acceptance proof at
each valuation whose standard-model box has the supplied margin. -/
theorem prove_scheduled_grid_at_numerals (m L H D : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e) (hD : 0 < termValue D e)
    (h : ∀ z, InBox (termValue L e) (termValue H e) z →
      (3 : ℝ)/termValue D e ≤ ‖(character (termValue m e) hm).LFunction z‖) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] (scheduledGridBit m L H D ≐ one).subst (fun i => num (e i)) := by
  have reflect := bounded_reflection (Γ := ([] : List (Fm PTm n))) originalGrid (schedule m L H D)
  have equivalence := naturalTerms_sound reflect e (by simp)
  have ht := ComplexQuarticGridProgram.holds_grid_of_certificate _ _ _ _
    (certified_grid_of_margin _ _ _ _ hm hL hD h)
  have hs : naturalTerms.Holds ((formula originalGrid).subst (schedule m L H D)) e := by
    rw [naturalTerms.holds_subst]
    change naturalTerms.Holds (formula originalGrid) (fun i => termValue (schedule m L H D i) e)
    rw [read_schedule]
    exact ht
  exact prove_eq_at_numerals _ _ e (equivalence.2 hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticGridSchedule
