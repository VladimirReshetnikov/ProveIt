import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralCharacterGridEndpoint

/-!
# The elementary and certified branches at all report numerals

The original signed-bound proof treats degree above the cutoff.
The complementary range can use the supplied exact character grid
evidence at the two report cutoffs.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralCharacterNumeralEndpoint

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open StandardArithmetic (eval_add eval_succ)
open StandardGaussianFiniteFolds (eval_numeral)
open PrimePowerCutoffEndpoint (prove_closed_le)
open LiteralCharacterBounds (PrincipalEvidence NonprincipalEvidence)
open LiteralCharacterGridEndpoint (prove_grh_matrix_at_numerals_of_gridEvidence)
open scoped Fm

/-- Above the cutoff the original elementary signed bounds give the
closed matrix at the report numerals. -/
theorem prove_grh_matrix_at_numerals_of_cutoff_lt_degree (d t : ℕ) (hnt : t+100 < d+1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      RHHierarchy.atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) := by
  let D : PTm 0 := num d
  let T : PTm 0 := num t
  have h : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt (cutoffTm T) (degreeTm D) := by
    apply prove_closed_le
    simp only [D,T,degreeTm,cutoffTm,eval_succ,eval_add,eval_numeral]
    exact Nat.succ_le_of_lt hnt
  have gap := AbsDiff.absd_le (trivial_forward degree_bound_closed D T h)
    (trivial_backward degree_bound_closed D T h)
  exact (readExcess D T).eqTrans (excess_zero_of_gap gap (isqrt_le _))

/-- The associated closed matrix is derivable at any fixed report
numerals if the character grids are supplied in the analytic range. -/
theorem prove_grh_matrix_at_numerals_of_gridEvidence_in_range (d t : ℕ)
    (hp : d+1 ≤ t+100 → ∀ q ∈ (d+1).divisors, ∀ y : ℕ, y = t+100 ∨ y = 2*(t+100) →
      PrincipalEvidence q (t+100) y)
    (hnp : d+1 ≤ t+100 → ∀ q ∈ (d+1).divisors, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ y : ℕ, y = t+100 ∨ y = 2*(t+100) → NonprincipalEvidence χ (t+100) y) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      RHHierarchy.atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) := by
  rcases _root_.le_or_gt (d+1) (t+100) with h | h
  · exact prove_grh_matrix_at_numerals_of_gridEvidence d t h (hp h) (hnp h)
  · exact prove_grh_matrix_at_numerals_of_cutoff_lt_degree d t h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralCharacterNumeralEndpoint
