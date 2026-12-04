import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramComputedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramSearch
import Mathlib.Data.Finset.Sort

/-!
# The actual computed prefix basis supplies the marking search

Read all live members of the literal table cell. Enumerate their
distinct numerical words in increasing order, and decode them through
the prescribed source row enumeration. The diagram encoder supplies
the original per-column fibre ordinals.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramComputedBasis

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingMarkingReading (Height family_row_at)
open TerminalFillingSourceBasis (sourceFillingRows)
open TerminalFillingSourceMarkingSearch (diagramMarkingSearchResult)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode)
open TerminalSourceDiagramBasis (prefixBasisCode prefix_basis_valid codedPrefixFamily)
open TerminalSourceDiagramLayout (CodeColumns sourceColumn sourceCodeLayout)
open TerminalSourceDiagramSearch (prove_prefix_diagram_marking_search_at_numerals)
open TerminalSourceDiagramProducts (PrefixFilling prefixMinorProduct)
open TerminalSourceDiagramComputedRows (CertifiedProfile computedFamily ComputedMember
  decodeComputedRows read_decoded_computed_row globalLabel global_label_injective
  prefix_product_of_word sourcePrefixWord read_source_prefix_word source_prefix_word_valid)
open TerminalRecursiveSourceFamily (assignment value)
open TerminalRecursiveSourceProducts (sourceProduct)
open TerminalSourceFamilyStageReading (WordMember)
open TerminalSourceFamilyTableProducts (compiled_family_independent)
open TerminalSourceBorelCoefficient (source_product_mem_space compiled_family_span_eq_source_space)

open scoped Fm BigOperators

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {A : PrefixDiagram Row Colour n m colour colourAt}

noncomputable section

/-- The set of distinct live numerical words in the actual table cell. -/
def computedCodes (B : CertifiedProfile A) : Finset ℕ :=
  (Finset.univ : Finset (Fin (value (length (computedFamily B))))).image
    fun i => value (entry (computedFamily B) (num i.val))

theorem computed_codes_iff (B : CertifiedProfile A) (v : ℕ) :
    v ∈ computedCodes B ↔ WordMember assignment (computedFamily B) v := by
  unfold computedCodes
  constructor
  · intro h
    obtain ⟨i, _, eq⟩ := Finset.mem_image.mp h
    exact ⟨i.val, i.isLt, eq⟩
  · rintro ⟨i, hi, eq⟩
    exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, eq⟩

/-- Enumerate the distinct numerical words in their increasing order. -/
def computedIndices (B : CertifiedProfile A) :
    Fin (computedCodes B).card ≃ ComputedMember B :=
  ((computedCodes B).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (computed_codes_iff B))

/-- The source family determined by the actual computed table. -/
def computedPrefixBasis (B : CertifiedProfile A) :
    Fin (computedCodes B).card → PrefixFilling A :=
  fun i => decodeComputedRows B (computedIndices B i)

/-- The literal marking code, in the diagram's original fibre ordinals. -/
def computedPrefixMarking (B : CertifiedProfile A) : PTm 0 :=
  prefixBasisCode A (computedPrefixBasis B)

theorem computed_prefix_marking_valid (B : CertifiedProfile A) :
    naturalTerms.Holds (markedRowsValid (sourceDiagramCode A) (computedPrefixMarking B)
      (num m) (num (computedCodes B).card)) Assignment :=
  prefix_basis_valid A (computedPrefixBasis B)

/-- The marked row word uses the inverse of the diagram's prescribed
colour-fibre enumeration at every live slot. -/
theorem computed_prefix_marking_fibre_at (B : CertifiedProfile A)
    (i : Fin (termValue (num (computedCodes B).card) Assignment)) (j : CodeColumns m)
    (r : Height (sourceDiagramCode A) (num m) Assignment j) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      entry (entry (entry (computedPrefixMarking B) (num i.val)) (num j.val)) (num r.val) ≐
        num (((A.fibre (sourceColumn j)).symm (codedPrefixFamily A (computedPrefixBasis B) i j r)).val) := by
  let F := codedPrefixFamily A (computedPrefixBasis B)
  let W := fun a => sourceFillingRows (sourceCodeLayout A) (F a)
  have read := family_row_at (Γ := []) (sourceDiagramCode A) (num m) (num (computedCodes B).card)
    Assignment W i j r
  exact read

private theorem computed_product_read (R : Type) [CommRing R] (B : CertifiedProfile A)
    (i : Fin (computedCodes B).card) :
    MvPolynomial.rename (globalLabel A) (prefixMinorProduct R A (computedPrefixBasis B i)) =
      sourceProduct R B.shape B.heights (num (computedIndices B i).val) :=
  prefix_product_of_word R B _ _ (read_decoded_computed_row B (computedIndices B i))

/-- The actual computed family supplies the diagram's source
independence and integral spanning statements. -/
theorem computed_prefix_basis (B : CertifiedProfile A) :
    (∀ (R : Type) [CommRing R],
        LinearIndependent R (fun i => prefixMinorProduct R A (computedPrefixBasis B i))) ∧
      (∀ V : PrefixFilling A, ∃ a : Fin (computedCodes B).card → ℤ,
        ∑ i, a i • prefixMinorProduct ℤ A (computedPrefixBasis B i) = prefixMinorProduct ℤ A V) := by
  constructor
  · intro R _
    apply LinearIndependent.of_comp (MvPolynomial.rename (globalLabel A)).toLinearMap
    have independent := (compiled_family_independent R B.shape n B.heights B.valid).comp
      (computedIndices B) (computedIndices B).injective
    simpa only [Function.comp_def, AlgHom.toLinearMap_apply, computed_product_read] using independent
  · intro V
    let Q := sourcePrefixWord B V
    let products (i : Fin (computedCodes B).card) :=
      sourceProduct ℤ B.shape B.heights (num (computedIndices B i).val)
    have member := source_product_mem_space ℤ B.shape n B.heights Q (source_prefix_word_valid B V)
    have span : Submodule.span ℤ
        (Set.range fun v : ComputedMember B => sourceProduct ℤ B.shape B.heights (num v.val)) =
          TerminalSourceBorelCoefficient.sourceSpace ℤ B.shape n B.heights :=
      compiled_family_span_eq_source_space ℤ B.shape n B.heights B.valid
    have reached : sourceProduct ℤ B.shape B.heights Q ∈ Submodule.span ℤ (Set.range products) := by
      have same : Set.range products =
          Set.range (fun v : ComputedMember B => sourceProduct ℤ B.shape B.heights (num v.val)) := by
        ext f
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨computedIndices B i, rfl⟩
        · rintro ⟨v, rfl⟩
          obtain ⟨i, hi⟩ := (computedIndices B).surjective v
          exact ⟨i, congrArg (fun x : ComputedMember B =>
            sourceProduct ℤ B.shape B.heights (num x.val)) hi⟩
      rw [same, span]
      exact member
    obtain ⟨a, eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 reached
    refine ⟨a, MvPolynomial.rename_injective (globalLabel A) (global_label_injective A) ?_⟩
    have read :
        MvPolynomial.rename (globalLabel A) (prefixMinorProduct ℤ A V) =
          sourceProduct ℤ B.shape B.heights Q :=
      prefix_product_of_word ℤ B Q V (read_source_prefix_word B V)
    change (MvPolynomial.rename (globalLabel A)).toLinearMap
      (∑ i, a i • prefixMinorProduct ℤ A (computedPrefixBasis B i)) =
        MvPolynomial.rename (globalLabel A) (prefixMinorProduct ℤ A V)
    rw [map_sum, read]
    simpa only [products, LinearMap.map_smul, AlgHom.toLinearMap_apply, computed_product_read] using eq

/-- The diagram-only search succeeds at the encoded numerals using the
actual computed source family for its witnesses. -/
theorem prove_computed_prefix_diagram_marking_search_at_numerals (A : PrefixDiagram Row Colour n m colour colourAt)
    (B : CertifiedProfile A) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      diagramMarkingSearchResult (sourceDiagramCode A) (num m) Assignment := by
  obtain ⟨independent, span⟩ := computed_prefix_basis B
  exact prove_prefix_diagram_marking_search_at_numerals A
    ⟨(computedCodes B).card, computedPrefixBasis B, independent, span⟩

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramComputedBasis
