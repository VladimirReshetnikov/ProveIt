import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianRowRank
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMarkedCoefficientBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingDiagramGrid

/-!
# Standard-model rank of the marked filling coefficients

The column-height budget and independence of the original marking
give full computed rank for the actual shared coefficient table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingRankReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.ConciseIPRA.PTm (succ)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalRankNullityCriterion (rank)
open StandardArithmetic (eval_succ)
open StandardGaussianRowRank (eval_transpose_rank_eq_of_independent)
open TerminalFillingDeterminantReading (fillingLabelsIn markingPolynomial)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingDiagramGrid (increasingPolynomials markedFullRank)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalMarkedCoefficientBudget (markingDegreeBound common_table_rows_independent)

open scoped Fm BigOperators

set_option autoImplicit false

variable {k : ℕ}

/-- The rank is computed on the actual shared coefficient table. -/
theorem common_table_rank (F B b d r s : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labels : ∀ i : Fin (termValue s e), fillingLabelsIn (entry B (num i.val)) d e L)
    (radix : 1 < termValue b e)
    (budget : ∀ i : Fin (termValue s e), markingDegreeBound (entry B (num i.val)) d e < termValue b e)
    (indep : LinearIndependent ℂ (fun i : Fin (termValue s e) =>
      markingPolynomial (entry B (num i.val)) d e (labels i))) :
    let H := commonHorizon F B b d r s
    termValue (rank (transpose (coefficientTable B b d s H) s (succ H)) (succ H) s) e =
      termValue s e := by
  let H := commonHorizon F B b d r s
  change termValue (rank (transpose (coefficientTable B b d s H) s (succ H)) (succ H) s) e = _
  apply eval_transpose_rank_eq_of_independent
  have source := common_table_rows_independent F B b d r s e labels radix budget indep
  have width : termValue H e + 1 = termValue (succ H) e := (eval_succ H e).symm
  rw [Fintype.linearIndependent_iffₛ] at source ⊢
  intro a c h i
  refine source a c ?_ i
  funext j
  simpa only [H, Finset.sum_apply, Pi.smul_apply, Fin.val_cast] using congrFun h (Fin.cast width j)

/-- At valuations with the stated marking independence and column-height
budget, the original marked full-rank formula holds in the standard model. -/
theorem marked_full_rank_holds (D P b d count : PTm k) (e : Fin k → ℕ) {L : ℕ}
    (labels : ∀ i : Fin (termValue count e),
      fillingLabelsIn (entry (diagramPolynomials D P d count) (num i.val)) d e L)
    (radix : 1 < termValue b e)
    (budget : ∀ i : Fin (termValue count e),
      markingDegreeBound (entry (diagramPolynomials D P d count) (num i.val)) d e < termValue b e)
    (indep : LinearIndependent ℂ (fun i : Fin (termValue count e) =>
      markingPolynomial (entry (diagramPolynomials D P d count) (num i.val)) d e (labels i))) :
    naturalTerms.Holds (markedFullRank D P b d count) e :=
  common_table_rank (increasingPolynomials D d) (diagramPolynomials D P d count) b d
    (retainedFillingCount D d) count e labels radix budget indep

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingRankReading
