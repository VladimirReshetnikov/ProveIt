import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorComputedApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianGridRootBudget

/-!
# Reading the finite quartic Taylor coefficient table

The original Horner fold interprets the table in the centered variable.
Adding the report's anchor to the query gives the same value as the
shifted computed approximation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorTableReading

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (evaluate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_eq eval_eq_single holds_lt eval_succ eval_monus)
open StandardGaussian (readGaussian readGaussian_subst readGaussian_congr)
open StandardGaussianFiniteFolds (bufferPolynomial prefix_coefficient_inside prefix_coefficient_outside
  read_eq_of_value_eq read_evaluate eval_numeral)
open GaussianGridRootBudget (coeff_shifted_zero eval_shifted_eq_eval_centered)
open QuarticTaylorCoefficientTable
open QuarticTaylorCoefficientError (computedCoefficient)
open QuarticTaylorCoefficientProgram (scheduledCoefficientF)
open QuarticTaylorApproximation (anchor terms)
open QuarticTaylorComputedApproximation (computedApproximant coefficientPrecision)
open FiniteCauchyApproximation (shifted)
open scoped Fm

variable {n : ℕ}

private theorem read_row (N m J s i : PTm n) (e : Fin n → ℕ) :
    readGaussian (row N m J s i) e =
      computedCoefficient (termValue m e) (termValue J e) (termValue s e)
        (termValue N e-(termValue i e+1)) := by
  let v : PTm 4 := ConciseIPRA.PTm.app scheduledCoefficientF ![var 0,var 1,var 2,var 3]
  let σ : Fin 4 → PTm n := ![m,J,s,monus N (succ i)]
  have hv : Syn.subst σ v = row N m J s i := by
    unfold v row
    simp only [ConciseIPRA.PTm.subst_app]
    congr 1
    funext j
    fin_cases j <;> change Syn.subst σ (var _) = _ <;> rw [Syn.subst_var] <;> rfl
  rw [← hv,readGaussian_subst]
  unfold computedCoefficient
  change readGaussian v _ = readGaussian v _
  congr 1
  funext t
  fin_cases t <;> simp [σ,eval_monus,eval_succ]

/-- Every actual stored entry reads as the computed coefficient of its
displayed degree. -/
theorem read_entry (N m J s i : PTm n) (e : Fin n → ℕ) (hi : termValue i e < termValue N e) :
    readGaussian (entry (table N m J s) i) e =
      computedCoefficient (termValue m e) (termValue J e) (termValue s e)
        (termValue N e-(termValue i e+1)) := by
  have h := eval_eq_single e ((holds_lt _ _ e).2 hi) (lookup N m J s i Prf.hyp0)
  rw [read_eq_of_value_eq e h,read_row]

/-- The standard polynomial of the actual table has the intended
coefficient of each retained degree, with no positive-degree reversal. -/
theorem bufferPolynomial_eq (N m J s : PTm n) (e : Fin n → ℕ) :
    bufferPolynomial (table N m J s) e =
      shifted (computedCoefficient (termValue m e) (termValue J e) (termValue s e))
        0 (termValue N e) := by
  ext j
  unfold bufferPolynomial
  rw [StandardArithmetic.eval_eq e (table_length N m J s),coeff_shifted_zero]
  by_cases hj : j < termValue N e
  · rw [if_pos hj,prefix_coefficient_inside _ _ _ _ hj]
    have hindex : termValue (num (termValue N e-1-j)) e < termValue N e := by
      rw [eval_numeral]
      omega
    rw [read_entry _ _ _ _ _ e hindex,eval_numeral]
    congr 1
    omega
  · rw [if_neg hj,prefix_coefficient_outside _ _ _ _ (Nat.le_of_not_gt hj)]

/-- The actual PR4 table output, evaluated with the existing Horner
program on a centered input. -/
theorem read_compiled_evaluation (N m J s x : PTm n) (e : Fin n → ℕ) :
    readGaussian (evaluate (ConciseIPRA.PTm.app tableF ![N,m,J,s]) x) e =
      (shifted (computedCoefficient (termValue m e) (termValue J e) (termValue s e))
        0 (termValue N e)).eval (readGaussian x e) := by
  have h : ([] : List (Fm PTm n)) ⊢[PRAAx]
      evaluate (ConciseIPRA.PTm.app tableF ![N,m,J,s]) x ≐ evaluate (table N m J s) x := by
    ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [table_at N m J s,.eqRefl _]
  rw [readGaussian_congr e h,read_evaluate,bufferPolynomial_eq]

/-- At the checked Taylor degree and precision the literal table's
Horner evaluation is the computed approximant at the uncentered point. -/
theorem read_computed_approximant (N m J s k x : PTm n) (e : Fin n → ℕ)
    (hN : termValue N e = terms (4*termValue m e+1) (termValue J e) (termValue k e))
    (hs : termValue s e = coefficientPrecision (4*termValue m e+1) (termValue J e) (termValue k e)) :
    readGaussian (evaluate (ConciseIPRA.PTm.app tableF ![N,m,J,s]) x) e =
      (computedApproximant (termValue m e) (termValue J e) (termValue k e)).eval
        (readGaussian x e+(anchor (termValue J e) : ℂ)) := by
  rw [read_compiled_evaluation,hN,hs,computedApproximant,
    eval_shifted_eq_eval_centered _ (anchor (termValue J e) : ℂ),add_sub_cancel_right]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorTableReading
