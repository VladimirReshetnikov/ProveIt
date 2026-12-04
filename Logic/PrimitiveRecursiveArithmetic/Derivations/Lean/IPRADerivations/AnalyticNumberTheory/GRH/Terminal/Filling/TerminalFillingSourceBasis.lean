import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkingProduct

/-!
# Transfer the source minor family to the coded diagram

A source column takes the first positions in a row-coloured variable
array. Its coded counterpart can select any column indices if the labels
at those indices represent the same prefix variables. Encoding and
decoding need only be inverse on the variables that are used.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSourceBasis

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalDiagramRadix (diagramLabelCount diagram_labels_in)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingIntegralReading (markingOver)
open TerminalFillingMarkingReading (Columns Height Rows Filling fillingFamilyCode
  fillingProduct originalLabel read_marked_product read_marked_product_from_rows)

open scoped BigOperators

set_option autoImplicit false

variable {k : ℕ} {Row Colour : Type}

/-- Compatibility of the coded selectors with the shared source variable array. -/
structure SourceLayout (D d : PTm k) (e : Fin k → ℕ)
    (colour : Row → Colour) (colourAt : Columns d e → Colour) where
  rows (j : Columns d e) : Rows D d e j ≃ {a // colour a = colourAt j}
  encode : Row × ℕ → Fin (termValue (diagramLabelCount D) e)
  decode : Fin (termValue (diagramLabelCount D) e) → Option (Row × ℕ)
  cell (j : Columns d e) (r : Rows D d e j) (c : Height D d e j) :
    originalLabel D d e j r c = (encode ((rows j r).val, c.val)).val
  faithful (j : Columns d e) (r : Rows D d e j) (c : Height D d e j) :
    decode (encode ((rows j r).val, c.val)) = some ((rows j r).val, c.val)

abbrev SourceFilling (D d : PTm k) (e : Fin k → ℕ)
    (colour : Row → Colour) (colourAt : Columns d e → Colour) :=
  (j : Columns d e) → Height D d e j → {a // colour a = colourAt j}

/-- The source's product of minors on a filling's rows and the first positions. -/
noncomputable def sourceMinorProduct (R : Type) [CommRing R] (D d : PTm k) (e : Fin k → ℕ)
    {colour : Row → Colour} {colourAt : Columns d e → Colour}
    (T : SourceFilling D d e colour colourAt) : MvPolynomial (Row × ℕ) R :=
  ∏ j : Columns d e,
    Matrix.det (Matrix.of fun r (c : Height D d e j) => MvPolynomial.X (R := R) ((T j r).val, c.val))

variable {D d : PTm k} {e : Fin k → ℕ} {colour : Row → Colour} {colourAt : Columns d e → Colour}

/-- Use the prescribed per-column enumeration to encode each source row. -/
def sourceFillingRows (layout : SourceLayout D d e colour colourAt)
    (T : SourceFilling D d e colour colourAt) : Filling D d e :=
  fun j r => (layout.rows j).symm (T j r)

/-- The marking expected by the existing compiler, for a prescribed family in source order. -/
def sourceFamilyCode (layout : SourceLayout D d e colour colourAt) (count : PTm k)
    (T : Fin (termValue count e) → SourceFilling D d e colour colourAt) : PTm k :=
  fillingFamilyCode D d count e fun i => sourceFillingRows layout (T i)

private theorem rename_sourceMinorProduct {σ : Type} (R : Type) [CommRing R]
    (f : Row × ℕ → σ) (T : SourceFilling D d e colour colourAt) :
    MvPolynomial.rename f (sourceMinorProduct R D d e T) =
      ∏ j : Columns d e, Matrix.det (Matrix.of fun r (c : Height D d e j) =>
        MvPolynomial.X (R := R) (f ((T j r).val, c.val))) := by
  classical
  rw [sourceMinorProduct, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [AlgHom.map_det]
  congr 1
  funext r c
  exact MvPolynomial.rename_X f ((T j r).val, c.val)

set_option maxHeartbeats 300000 in
/-- Identify any coded marking whose row indices enumerate the prescribed source fillings. -/
theorem read_source_marking_from_rows (R : Type) [CommRing R]
    (layout : SourceLayout D d e colour colourAt) (P count : PTm k)
    (T : Fin (termValue count e) → SourceFilling D d e colour colourAt)
    (hRows : ∀ (i : Fin (termValue count e)) (j : Columns d e) (r : Height D d e j),
      termValue (entry (entry (entry P (num i.val)) (num j.val)) (num r.val)) e =
        (sourceFillingRows layout (T i) j r).val)
    (i : Fin (termValue count e)) :
    markingOver R (entry (diagramPolynomials D P d count) (num i.val)) d e
        (diagram_labels_in D P d count e i) =
      MvPolynomial.rename layout.encode (sourceMinorProduct R D d e (T i)) := by
  rw [read_marked_product_from_rows R D P d count e
    (fun i => sourceFillingRows layout (T i)) hRows
    (fun j r c => layout.encode ((layout.rows j r).val, c.val)) layout.cell i,
    rename_sourceMinorProduct]
  simp only [fillingProduct, sourceFillingRows, Equiv.apply_symm_apply]

set_option maxHeartbeats 300000 in
/-- The compiled marking represents the actual source products with the coded variable labels. -/
theorem read_source_marking (R : Type) [CommRing R] (layout : SourceLayout D d e colour colourAt)
    (count : PTm k) (T : Fin (termValue count e) → SourceFilling D d e colour colourAt)
    (i : Fin (termValue count e)) :
    let P := sourceFamilyCode layout count T
    markingOver R (entry (diagramPolynomials D P d count) (num i.val)) d e
        (diagram_labels_in D P d count e i) =
      MvPolynomial.rename layout.encode (sourceMinorProduct R D d e (T i)) := by
  dsimp only [sourceFamilyCode]
  rw [read_marked_product R D d count e
    (fun i => sourceFillingRows layout (T i))
    (fun j r c => layout.encode ((layout.rows j r).val, c.val)) layout.cell i,
    rename_sourceMinorProduct]
  simp only [fillingProduct, sourceFillingRows, Equiv.apply_symm_apply]

private theorem decode_source_marking (R : Type) [CommRing R]
    (layout : SourceLayout D d e colour colourAt) (T : SourceFilling D d e colour colourAt) :
    MvPolynomial.rename layout.decode
      (MvPolynomial.rename layout.encode (sourceMinorProduct R D d e T)) =
      MvPolynomial.rename some (sourceMinorProduct R D d e T) := by
  rw [MvPolynomial.rename_rename, rename_sourceMinorProduct, rename_sourceMinorProduct]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  funext r c
  apply congrArg MvPolynomial.X
  have h := layout.faithful j ((layout.rows j).symm (T j r)) c
  simpa only [Equiv.apply_symm_apply, Function.comp_apply] using h

set_option maxHeartbeats 300000 in
/-- Ring independence of a source basis transfers to the exact compiled marking. -/
theorem source_marking_independent (R : Type) [CommRing R]
    (layout : SourceLayout D d e colour colourAt) (count : PTm k)
    (T : Fin (termValue count e) → SourceFilling D d e colour colourAt)
    (hT : LinearIndependent R fun i => sourceMinorProduct R D d e (T i)) :
    let P := sourceFamilyCode layout count T
    LinearIndependent R (fun i : Fin (termValue count e) =>
      markingOver R (entry (diagramPolynomials D P d count) (num i.val)) d e
        (diagram_labels_in D P d count e i)) := by
  classical
  simp_rw [read_source_marking R layout count T]
  let f := (MvPolynomial.rename (R := R) (some : Row × ℕ → Option (Row × ℕ))).toLinearMap
  have hf : Function.Injective f := MvPolynomial.rename_injective some (fun _ _ h => Option.some.inj h)
  have hi := hT.map' f (LinearMap.ker_eq_bot.mpr hf)
  change LinearIndependent R (fun i => MvPolynomial.rename some (sourceMinorProduct R D d e (T i))) at hi
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro a h
  apply hi a
  simpa only [map_sum, map_smul, map_zero, AlgHom.toLinearMap_apply, decode_source_marking] using
    congrArg (MvPolynomial.rename layout.decode).toLinearMap h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSourceBasis
