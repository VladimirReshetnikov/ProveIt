import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDeterminantReading
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Radix and coefficient coverage for the original marked filling table
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMarkedCoefficientBudget

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_lt holds_le eval_succ)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalMarkedKronecker (digitsBound)
open TerminalFillingDeterminantReading
  (labelsIn variableMatrix fillingLabelsIn markingPolynomial actual_coefficient_rows_independent)
open TerminalFillingPolynomialProduct (fillingPolynomial filling_polynomial_length)
open TerminalFillingPolynomialRows
  (commonHorizon coefficientTable rowPolynomial bufferDegree degree_le_common_right)

open scoped Fm BigOperators

variable {k : ℕ}

private theorem variable_det_degree (E m : PTm k) (e : Fin k → ℕ) {N : ℕ} (h : labelsIn E m e N) :
    (variableMatrix E m e h).det.totalDegree ≤ termValue m e := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [variableMatrix]

/-- The sum of all selected column heights bounds the total degree of the original marking. -/
def markingDegreeBound (F d : PTm k) (e : Fin k → ℕ) : ℕ :=
  ∑ i : Fin (termValue d e), termValue (sndT (entry F (num i.val))) e

theorem marking_degree_le (F d : PTm k) (e : Fin k → ℕ) {N : ℕ} (h : fillingLabelsIn F d e N) :
    (markingPolynomial F d e h).totalDegree ≤ markingDegreeBound F d e := by
  classical
  unfold markingPolynomial markingDegreeBound
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact variable_det_degree _ _ e (h i)

theorem marking_digitsBound (F d : PTm k) (e : Fin k → ℕ) {N b : ℕ} (h : fillingLabelsIn F d e N)
    (hb : markingDegreeBound F d e < b) : digitsBound b (markingPolynomial F d e h) := by
  intro v hv i
  exact _root_.lt_of_le_of_lt
    ((MvPolynomial.le_degreeOf_of_mem_support i hv).trans
      ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (marking_degree_le F d e h))) hb

theorem common_horizon_covers (F B b d r s : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue s e)) :
    termValue (length (fillingPolynomial (entry B (num i.val)) b d)) e ≤
      termValue (commonHorizon F B b d r s) e + 1 := by
  let U := fillingPolynomial (entry B (num i.val)) b d
  let H := commonHorizon F B b d r s
  have bound : ([] : List (Fm PTm k)) ⊢[PRAAx] lt (num i.val) s ⟶ le (bufferDegree U) H :=
    .impI (degree_le_common_right F B b d r s (num i.val) Prf.hyp0)
  have h := (holds_le (bufferDegree U) H e).1 (naturalTerms_sound bound e (by simp)
    ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using i.isLt)))
  have size : termValue (length U) e = termValue (succ (bufferDegree U)) e :=
    StandardArithmetic.eval_eq e (filling_polynomial_length (entry B (num i.val)) b d)
  rw [size,eval_succ]
  exact Nat.succ_le_succ h

/-- The literal shared coefficient table preserves independence at any radix larger than all the
selected column height sums. -/
theorem common_table_rows_independent (F B b d r s : PTm k) (e : Fin k → ℕ) {N : ℕ}
    (labels : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e N)
    (radix : 1 < termValue b e)
    (budget : ∀ i : Fin (termValue s e), markingDegreeBound (entry B (num i.val)) d e < termValue b e)
    (independent : LinearIndependent ℂ (fun (i : Fin (termValue s e)) =>
      markingPolynomial (entry B (num i.val)) d e (labels i))) :
    let H := commonHorizon F B b d r s
    LinearIndependent ℂ (fun (i : Fin (termValue s e)) (j : Fin (termValue H e + 1)) =>
      readGaussian (cell (coefficientTable B b d s H) (num i.val) (num j.val)) e) := by
  exact actual_coefficient_rows_independent B b d s (commonHorizon F B b d r s) e labels radix
    (fun i => marking_digitsBound (entry B (num i.val)) d e (labels i) (budget i))
    (common_horizon_covers F B b d r s e) independent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalMarkedCoefficientBudget
