import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkingBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkingSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkingValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceBoundedSearch

/-!
# Search for the marking from the original diagram

The source family is a witness for success of the outer search. The
input to the actual program consists only of the diagram and its
number of columns. The count and code bounds are computed from
these inputs.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSourceMarkingSearch

open_ipra
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations
open BoundedSyntax (BFm formula)
open BoundedPairSearch (limit subst_limit)
open StandardArithmetic (holds_lt)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open TerminalDiagramRadix (diagramRadix markedRowsValidSyntax formula_markedRowsValid)
open TerminalFillingDiagramGrid (markedRowsValid subst_markedRowsValid)
open TerminalFillingMarkingBounds
  (markingCountBound subst_markingCountBound markingCodeBound subst_markingCodeBound
    count_lt_marking_count_bound family_code_lt_marking_code_bound)
open TerminalFillingMarkingReading (Columns Filling)
open TerminalFillingMarkingSearch
  (markingSearch subst_markingSearch certificateLimit marking_search_of_witness marking_search_certificate)
open TerminalFillingMarkingValidity (encoded_marking_valid)
open TerminalFillingProductAction (fillingValid)
open TerminalFillingSearchProgram
  (computedDiagramSearchResult diagramSearchWithComputedBounds subst_diagramSearchWithComputedBounds
    subst_diagramInverseSearchBound subst_diagramExpansionSearchBound)
open TerminalFillingSourceBasis
  (SourceLayout SourceFilling sourceFamilyCode sourceFillingRows sourceMinorProduct)
open TerminalFillingSourceBoundedSearch (prove_source_basis_search_at_numerals)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ} {Row Colour : Type} {D d : PTm k} {e : Fin k → ℕ}
    {colour : Row → Colour} {colourAt : Columns d e → Colour}

/-- The marking search with both bounds computed from the original diagram. -/
def diagramMarkingSearch (D d : PTm k) : PTm k :=
  markingSearch D d (markingCodeBound D d) (markingCountBound D d)

/-- Success and the actual integral certificate for the returned marking at these numerals. -/
def diagramMarkingSearchResult (D d : PTm k) (e : Fin k → ℕ) : Fm PTm 0 :=
  let σ : Fin k → PTm 0 := fun i => num (e i)
  let D' := Syn.subst σ D
  let d' := Syn.subst σ d
  let A := Syn.subst σ (markingCodeBound D d)
  let C := Syn.subst σ (markingCountBound D d)
  let p := Syn.subst σ (diagramMarkingSearch D d)
  let P := fstT p
  let count := sndT p
  let w := diagramSearchWithComputedBounds D' P d' count
  lt p (limit A C) ⋏ (markedRowsValid D' P d' count ⋏
    diagramCertificateBit D' P (diagramRadix D' d') d' count (fstT w) (sndT w) ≐ one)

private theorem prove_lt_at_numerals (x y : PTm k) (e : Fin k → ℕ)
    (h : termValue x e < termValue y e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] lt (Syn.subst (fun i => num (e i)) x)
      (Syn.subst (fun i => num (e i)) y) := by
  have proof := prove_bounded_at_numerals (BFm.lt x y) e ((holds_lt x y e).2 h)
  change ([] : List (Fm PTm 0)) ⊢[PRAAx] (lt x y).subst (fun i => num (e i)) at proof
  simpa only [subst_lt] using proof

/-- A supplied source basis proves success of the diagram-only program at these numerals. -/
theorem prove_source_marking_search_at_numerals (layout : SourceLayout D d e colour colourAt)
    (valid : naturalTerms.Holds (fillingValid D d) e)
    (count : PTm k) (T : Fin (termValue count e) → SourceFilling D d e colour colourAt)
    (independent : ∀ (R : Type) [CommRing R], LinearIndependent R (fun i => sourceMinorProduct R D d e (T i)))
    (span : ∀ A : SourceFilling D d e colour colourAt, ∃ c : Fin (termValue count e) → ℤ,
      ∑ i, c i • sourceMinorProduct ℤ D d e (T i) = sourceMinorProduct ℤ D d e A) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] diagramMarkingSearchResult D d e := by
  let Q := sourceFamilyCode layout count T
  let words : Fin (termValue count e) → Filling D d e := fun i => sourceFillingRows layout (T i)
  have injT : Function.Injective T := by
    intro i j h
    exact (independent ℤ).injective (congrArg (sourceMinorProduct ℤ D d e) h)
  have injWords : Function.Injective words := by
    intro i j h
    apply injT
    funext a b
    exact (layout.rows a).symm.injective (congrFun (congrFun h a) b)
  have modelCount := count_lt_marking_count_bound D d count e words injWords
  have modelCode : termValue Q e < termValue (markingCodeBound D d) e :=
    family_code_lt_marking_code_bound D d count e words modelCount.le
  let σ : Fin k → PTm 0 := fun i => num (e i)
  let D' := Syn.subst σ D
  let Q' := Syn.subst σ Q
  let d' := Syn.subst σ d
  let N := Syn.subst σ count
  let A := Syn.subst σ (markingCodeBound D d)
  let C := Syn.subst σ (markingCountBound D d)
  have modelValid : naturalTerms.Holds (markedRowsValid D Q d count) e :=
    encoded_marking_valid D d count e words
  have hValid : ([] : List (Fm PTm 0)) ⊢[PRAAx] markedRowsValid D' Q' d' N := by
    simpa only [formula_markedRowsValid,subst_markedRowsValid,D',Q',d',N,σ] using
      prove_bounded_at_numerals (markedRowsValidSyntax D Q d count) e modelValid
  have hInner : ([] : List (Fm PTm 0)) ⊢[PRAAx]
      lt (diagramSearchWithComputedBounds D' Q' d' N) (certificateLimit D' Q' d' N) := by
    have h := (prove_source_basis_search_at_numerals layout valid count T independent span).andE₁
    change ([] : List (Fm PTm 0)) ⊢[PRAAx]
      lt (Syn.subst σ (diagramSearchWithComputedBounds D Q d count))
        (limit (Syn.subst σ (TerminalFillingSearchProgram.diagramInverseSearchBound D Q d count))
          (Syn.subst σ (TerminalFillingSearchProgram.diagramExpansionSearchBound D Q d count))) at h
    simpa only [subst_diagramSearchWithComputedBounds,subst_diagramInverseSearchBound,
      subst_diagramExpansionSearchBound,certificateLimit,D',Q',d',N] using h
  have success := marking_search_of_witness D' Q' d' N A C
    (prove_lt_at_numerals _ _ e modelCode) (prove_lt_at_numerals _ _ e modelCount) hValid hInner
  simpa only [diagramMarkingSearchResult,diagramMarkingSearch,subst_markingSearch,
    subst_markingCodeBound,subst_markingCountBound,D',d',A,C,σ] using
    success.andI (marking_search_certificate D' d' A C success).andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSourceMarkingSearch
