import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceMarkingSearch

/-!
# Search for a source marking in the constructed diagram

The finite source basis supplies witnesses for the proof. The actual
bounded program runs only on the encoded diagram and its column count.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramSearch

open_ipra
open TerminalFillingSourceMarkingSearch (diagramMarkingSearchResult prove_source_marking_search_at_numerals)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode)
open TerminalSourceDiagramBasis (codedPrefixFamily prefix_basis_source_hypotheses)
open TerminalSourceDiagramLayout (sourceCodeLayout)
open TerminalSourceDiagramProducts (PrefixFilling prefixMinorProduct)
open TerminalSourceDiagramValidity (source_code_valid)

open scoped BigOperators

set_option autoImplicit false

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

/-- A finite source basis proves success of the literal diagram-only
marking search, with the layout and guards supplied by the encoder. -/
theorem prove_prefix_diagram_marking_search_at_numerals (A : PrefixDiagram Row Colour n m colour colourAt)
    (basis : ∃ s : ℕ, ∃ T : Fin s → PrefixFilling A,
      (∀ (R : Type) [CommRing R], LinearIndependent R (fun i => prefixMinorProduct R A (T i))) ∧
      (∀ V : PrefixFilling A, ∃ a : Fin s → ℤ,
        ∑ i, a i • prefixMinorProduct ℤ A (T i) = prefixMinorProduct ℤ A V)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      diagramMarkingSearchResult (sourceDiagramCode A) (num m) Assignment := by
  obtain ⟨s, T, independent, span⟩ := basis
  obtain ⟨independent', span'⟩ := prefix_basis_source_hypotheses A T independent span
  exact prove_source_marking_search_at_numerals (sourceCodeLayout A) (source_code_valid A)
    (num s) (codedPrefixFamily A T) independent' span'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramSearch
