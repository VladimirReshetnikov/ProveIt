import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramComputedBasis

/-!
# Construct the certified source profile from the finite diagram itself

The column heights are the digits of a fixed-radix word. Its horizon is
one more than the maximum original height, including when the column
set is empty. Number a colour by its first position in the finite
list of original row and column colours.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramComputedSearch

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (data digit digitBody)
open RuntimeDeterminantPermutationReading (digits_of_list)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode)
open TerminalSourceDiagramComputedRows (CertifiedProfile)
open TerminalSourceDiagramComputedBasis (prove_computed_prefix_diagram_marking_search_at_numerals)
open TerminalFillingSourceMarkingSearch (diagramMarkingSearchResult)
open TerminalSourceFamilyShapeReading (ProfileValid)
open TerminalSourceHeightWords (decodedHeights heightRadix decoded_heights_bounded decoded_height_at)
open TerminalRecursiveSourceFamily (SourceShape assignment value heightAtCode rowColour columnColour)
open TerminalSignedTableReading (vectorCode vector_entry)
open StandardArithmetic (eval_succ eval_pw eval_rem eval_quo holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped Fm BigOperators

set_option autoImplicit false
set_option maxHeartbeats 250000

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

noncomputable section

private def sourceColours (A : PrefixDiagram Row Colour n m colour colourAt) : List Colour :=
  List.ofFn (colour ∘ A.enumeration.symm) ++ List.ofFn colourAt

private def colourTag (A : PrefixDiagram Row Colour n m colour colourAt) (q : Colour) : ℕ := by
  classical
  exact (sourceColours A).idxOf q

private theorem colour_test (A : PrefixDiagram Row Colour n m colour colourAt) (a : Fin n) (j : Fin m) :
    colourTag A (colour (A.enumeration.symm a)) = colourTag A (colourAt j) ↔
      colour (A.enumeration.symm a) = colourAt j := by
  classical
  unfold colourTag
  exact List.idxOf_inj (List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩))

private def heightHorizon (A : PrefixDiagram Row Colour n m colour colourAt) : ℕ :=
  Finset.univ.sup A.heights + 1

private def heightDigits (A : PrefixDiagram Row Colour n m colour colourAt) : List ℕ :=
  List.ofFn A.heights

private def heightNumber (A : PrefixDiagram Row Colour n m colour colourAt) : ℕ :=
  Nat.ofDigits (heightHorizon A + 1) (heightDigits A)

private def originalHeightCode (A : PrefixDiagram Row Colour n m colour colourAt) : PTm 0 :=
  decodedHeights (num (heightHorizon A)) (num m) (num (heightNumber A))

private theorem horizon_pos (A : PrefixDiagram Row Colour n m colour colourAt) :
    0 < heightHorizon A := by simp [heightHorizon]

private theorem all_digits_bounded (A : PrefixDiagram Row Colour n m colour colourAt) :
    ∀ x ∈ heightDigits A, x < heightHorizon A + 1 := by
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  have le : A.heights j ≤ Finset.univ.sup A.heights :=
    Finset.le_sup (Finset.mem_univ j)
  simpa only [heightHorizon] using (show A.heights j < Finset.univ.sup A.heights + 1 + 1 by omega)

private theorem original_height_at (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    heightAtCode (originalHeightCode A) j.val = A.heights j := by
  let L : PTm 0 := num (heightHorizon A)
  let N : PTm 0 := num m
  let c : PTm 0 := num (heightNumber A)
  let i : PTm 0 := num j.val
  let B := heightHorizon A + 1
  have proof : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt i N ⟶
      entry (decodedHeights L N c) i ≐ digit (heightRadix L) c i :=
    .impI (decoded_height_at L N c i Prf.hyp0)
  have read : termValue (entry (decodedHeights L N c) i) assignment =
      termValue (digit (heightRadix L) c i) assignment :=
    naturalTerms_sound proof assignment (by simp) ((holds_lt _ _ assignment).2
      (by simpa only [i, N, eval_numeral] using j.isLt))
  have radix : termValue (heightRadix L) assignment = B := by
    simp only [L, B, heightRadix, eval_succ, eval_numeral]
  have pos : 0 < termValue (heightRadix L) assignment := by rw [radix]; exact Nat.zero_lt_succ _
  have power : 0 < termValue (pw (heightRadix L) i) assignment := by
    rw [eval_pw]
    exact Nat.pow_pos pos
  change termValue (entry (decodedHeights L N c) i) assignment = A.heights j
  rw [read, digit, eval_rem _ _ _ pos, eval_quo _ _ _ power, eval_pw, radix]
  have digits := digits_of_list B (Nat.succ_lt_succ (horizon_pos A)) (heightDigits A) j.val
    (by simpa only [heightDigits, List.length_ofFn] using j.isLt) (all_digits_bounded A)
  simpa only [c, i, eval_numeral, heightDigits, heightNumber, List.getElem_ofFn] using digits

private def originalShape (A : PrefixDiagram Row Colour n m colour colourAt) : SourceShape where
  columns := m
  horizon := heightHorizon A
  rowColours := vectorCode fun a : Fin n => num (colourTag A (colour (A.enumeration.symm a)))
  columnColours := vectorCode fun j : Fin m => num (colourTag A (colourAt j))

private theorem original_row_colour (A : PrefixDiagram Row Colour n m colour colourAt) (a : Fin n) :
    rowColour (originalShape A) a.val = colourTag A (colour (A.enumeration.symm a)) :=
  (StandardArithmetic.eval_eq assignment (vector_entry _ a)).trans (eval_numeral _ _)

private theorem original_column_colour (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    columnColour (originalShape A) j.val = colourTag A (colourAt j) :=
  (StandardArithmetic.eval_eq assignment (vector_entry _ j)).trans (eval_numeral _ _)

/-- Compute and certify a bounded canonical height profile and matching
finite colour tests directly from the original diagram. -/
def originalCertifiedProfile (A : PrefixDiagram Row Colour n m colour colourAt) :
    CertifiedProfile A where
  shape := originalShape A
  heights := originalHeightCode A
  columns_eq := rfl
  valid :=
    ⟨decoded_heights_bounded (num (heightHorizon A)) (num m) (num (heightNumber A)),
      digitBody, data (heightRadix (num (heightHorizon A))) (num (heightNumber A)), .eqRefl _⟩
  height_eq j := original_height_at A j
  fibre_test j a := by
    change rowColour (originalShape A) a.val = columnColour (originalShape A) j.val ↔
      colour (A.enumeration.symm a) = colourAt j
    rw [original_row_colour, original_column_colour]
    exact colour_test A a j

/-- The source diagram alone supplies the fixed-numeral marking search. -/
theorem prove_original_prefix_diagram_marking_search_at_numerals
    (A : PrefixDiagram Row Colour n m colour colourAt) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      diagramMarkingSearchResult (sourceDiagramCode A) (num m) Assignment :=
  prove_computed_prefix_diagram_marking_search_at_numerals A (originalCertifiedProfile A)

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramComputedSearch
