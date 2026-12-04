import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceSpan
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSearchProgram

/-! # The bounded diagram search for a supplied source basis -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSourceBoundedSearch

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open TerminalFillingSearchProgram (computedDiagramSearchResult prove_computed_diagram_search_at_numerals)
open TerminalFillingMarkingReading (Columns)
open TerminalFillingProductAction (fillingValid)
open TerminalFillingSourceBasis (SourceLayout SourceFilling sourceFamilyCode sourceMinorProduct)
open TerminalFillingSourceSpan (source_basis_hypotheses)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ} {Row Colour : Type} {D d : PTm k} {e : Fin k → ℕ}
    {colour : Row → Colour} {colourAt : Columns d e → Colour}

/-- For this encoded source basis, the literal bounded search succeeds at
the bounds computed from the diagram in the closed numerical instance. -/
theorem prove_source_basis_search_at_numerals (layout : SourceLayout D d e colour colourAt)
    (valid : naturalTerms.Holds (fillingValid D d) e)
    (count : PTm k) (T : Fin (termValue count e) → SourceFilling D d e colour colourAt)
    (independent : ∀ (R : Type) [CommRing R], LinearIndependent R (fun i => sourceMinorProduct R D d e (T i)))
    (span : ∀ A : SourceFilling D d e colour colourAt, ∃ c : Fin (termValue count e) → ℤ,
      ∑ i, c i • sourceMinorProduct ℤ D d e (T i) = sourceMinorProduct ℤ D d e A) :
    let P := sourceFamilyCode layout count T
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      computedDiagramSearchResult D P d count e := by
  obtain ⟨hI, hS⟩ := source_basis_hypotheses layout valid count T independent span
  exact prove_computed_diagram_search_at_numerals D (sourceFamilyCode layout count T) d count e hI hS

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSourceBoundedSearch
