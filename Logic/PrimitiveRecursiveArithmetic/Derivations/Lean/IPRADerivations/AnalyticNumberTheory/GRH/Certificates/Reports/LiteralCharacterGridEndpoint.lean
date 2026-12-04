import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralCharacterBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.LiteralPrimeProductEndpoint

/-!
# Conditional closed numeral instances from exact character grid evidence

The standard-model divisor-family bounds instantiate the existing
numeral receiver at the report's fixed degree and cutoff. The returned
deduction is for those closed numerals.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralCharacterGridEndpoint

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LiteralCharacterBounds (PrincipalEvidence NonprincipalEvidence principalReportGrid
  nonprincipalReportGrid characterAtNumeral principalEvidence_of_proof nonprincipalEvidence_of_proof
  hasCharacterBounds_of_gridEvidence)
open NonprincipalExponentCoefficient (TableMatches)
open scoped Fm

/-- The original matrix at the supplied numerals follows from ordinary
finite grid evidence for all characters of the actual divisor family. -/
theorem prove_grh_matrix_at_numerals_of_gridEvidence (d t : ℕ) (hmn : d+1 ≤ t+100)
    (hp : ∀ q ∈ (d+1).divisors, ∀ y : ℕ, y = t+100 ∨ y = 2*(t+100) →
      PrincipalEvidence q (t+100) y)
    (hnp : ∀ q ∈ (d+1).divisors, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ y : ℕ, y = t+100 ∨ y = 2*(t+100) → NonprincipalEvidence χ (t+100) y) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      RHHierarchy.atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) :=
  LiteralPrimeProductEndpoint.prove_grh_matrix_at_numerals d t
    (hasCharacterBounds_of_gridEvidence (d+1) (t+100) (by omega) hmn (by omega) hp hnp)

/-- Closed proofs of the exact grid formulas feed the same closed
numeral receiver. The exponent-table matching hypotheses are ordinary
statements about the finite tables and complex characters. -/
theorem prove_grh_matrix_at_numerals_of_gridProofs (d t : ℕ) (hmn : d+1 ≤ t+100)
    (hp : ∀ q ∈ (d+1).divisors, ∀ y : ℕ, y = t+100 ∨ y = 2*(t+100) →
      ∃ D : ℕ, 0 < D ∧ (([] : List (Fm PTm 0)) ⊢[PRAAx] principalReportGrid q (t+100) y D))
    (hnp : ∀ q ∈ (d+1).divisors, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ y : ℕ, y = t+100 ∨ y = 2*(t+100) →
        ∃ (C : PTm 0) (h D : ℕ), 0 < h ∧ 0 < D ∧
          TableMatches C (num q) (num h) Fin.elim0 (characterAtNumeral χ) ∧
          (([] : List (Fm PTm 0)) ⊢[PRAAx] nonprincipalReportGrid C q h (t+100) y D)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      RHHierarchy.atom RiemannIPRA.excess (num d) zero zero (succ zero) (num t) := by
  refine prove_grh_matrix_at_numerals_of_gridEvidence d t hmn ?_ ?_
  · intro q hq y hy
    obtain ⟨D,hD,h⟩ := hp q hq y hy
    exact principalEvidence_of_proof (Nat.pos_of_mem_divisors hq) hD h
  · intro q hq χ hχ y hy
    obtain ⟨C,h,D,hh,hD,hrows,hgrid⟩ := hnp q hq χ hχ y hy
    exact nonprincipalEvidence_of_proof χ C hh hD hrows hgrid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LiteralCharacterGridEndpoint
