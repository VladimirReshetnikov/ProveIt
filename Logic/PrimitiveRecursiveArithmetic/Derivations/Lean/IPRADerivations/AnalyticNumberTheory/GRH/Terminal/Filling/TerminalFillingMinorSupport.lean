import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialMinor
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalNonzeroSummand

/-!
# A retained word at a nonzero minor coefficient
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMinorSupport

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalNonzeroSummand (firstNonzero subst_firstNonzero first_nonzero_of_sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)
open TerminalFillingPolynomialMinor (signedBody signed_body_at signedWordsAtDegree polynomialMinor
  horizon computed_minor_coefficient_at_degree termAddress signed_term_at_other_degree)
open scoped Fm

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read a retained ordinal contributing to the given minor degree.
A nonzero coefficient guarantees a successful bounded search. -/
def coefficientWord (E b m e : PTm n) : PTm n :=
  firstNonzero signedBody (count m) (pairT E (pairT b (pairT m e)))

ipra_subst coefficientWord [subst_firstNonzero, subst_count, subst_pairT]

theorem minor_coefficient_word_support (E b m e : PTm n)
    (he : Γ ⊢[PRAAx] le e (m*horizon E b m))
    (h : Γ ⊢[PRAAx] neg (entry (polynomialMinor E b m (horizon E b m))
      (monus (m*horizon E b m) e) ≐ qzero)) :
    Γ ⊢[PRAAx] lt (coefficientWord E b m e) (count m) ⋏
      (termAddress E b m (wordCode m (coefficientWord E b m e)) m ≐ e) := by
  let t := coefficientWord E b m e
  have live : Γ ⊢[PRAAx] neg (signedWordsAtDegree E b m e ≐ qzero) :=
    .impI (.impE h.wk ((computed_minor_coefficient_at_degree E b m e he).wk.eqTrans Prf.hyp0))
  have word := first_nonzero_of_sum signedBody (count m) (pairT E (pairT b (pairT m e))) live
  have degree : Γ ⊢[PRAAx] termAddress E b m (wordCode m t) m ≐ e := by
    refine .orE (eq_or_ne (termAddress E b m (wordCode m t) m) e) Prf.hyp0 ?_
    exact .botE _ (.impE word.andE₂.wk ((signed_body_at E b m t e).eqTrans
      (signed_term_at_other_degree E b m t e Prf.hyp0)))
  exact .andI word.andE₁ degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMinorSupport
