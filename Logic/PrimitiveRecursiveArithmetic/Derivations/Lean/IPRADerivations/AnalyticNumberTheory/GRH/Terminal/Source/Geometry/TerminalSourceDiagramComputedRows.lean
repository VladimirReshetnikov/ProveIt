import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceBorelCoefficient

/-!
# Read computed global row words in the diagram's original fibres

The source table is computed on the global row ordinals of the original
enumeration. A certified source profile synchronizes its columns,
heights, and colour tests with the prescribed diagram. Each decoded
word therefore determines the same source prefix filling.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramComputedRows

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open TerminalSourceDiagram (PrefixDiagram)
open TerminalSourceDiagramProducts (PrefixFilling prefixMinorProduct)
open TerminalRecursiveSourceFamily (SourceShape SourceFillingValid assignment value rowAt heightAtCode
  rowColour columnColour recursive_family_valid)
open TerminalRecursiveSourceProducts (sourceProduct)
open TerminalSourceFamilyShapeReading (ProfileValid packedShape packedHeight)
open TerminalSourceFamilyTable (familyAt)
open TerminalSourceFamilyStageReading (WordMember)
open TerminalSourceFamilyTableProducts (compiled_family_is_source)
open TerminalSignedTableReading (vectorCode vector_entry)
open TerminalBorderingLeadingTerm (prefixMinor)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped Fm BigOperators

set_option autoImplicit false
set_option maxHeartbeats 300000

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {A : PrefixDiagram Row Colour n m colour colourAt}

/-- Only the fibre tests used by actual diagram columns are required
to agree with the original row colours. -/
structure CertifiedProfile (A : PrefixDiagram Row Colour n m colour colourAt) where
  shape : SourceShape
  heights : PTm 0
  columns_eq : shape.columns = m
  valid : ProfileValid shape heights
  height_eq (j : Fin shape.columns) : heightAtCode heights j.val = A.heights (j.cast columns_eq)
  fibre_test (j : Fin shape.columns) (a : Fin n) :
    rowColour shape a.val = columnColour shape j.val ↔
      colour (A.enumeration.symm a) = colourAt (j.cast columns_eq)

/-- The literal table cell for the original input shape and row count. -/
def computedFamily (B : CertifiedProfile A) : PTm 0 :=
  familyAt (packedShape B.shape) (num n) (packedHeight B.shape B.heights)

abbrev ComputedMember (B : CertifiedProfile A) := {v : ℕ // WordMember assignment (computedFamily B) v}

/-- Both polynomial readers use the original global ordinal of each row. -/
def globalLabel (A : PrefixDiagram Row Colour n m colour colourAt) (x : Row × ℕ) : ℕ × ℕ :=
  ((A.enumeration x.1).val, x.2)

theorem global_label_injective (A : PrefixDiagram Row Colour n m colour colourAt) :
    Function.Injective (globalLabel A) := by
  intro u v h
  apply Prod.ext
  · apply A.enumeration.injective
    exact Fin.ext (congrArg Prod.fst h)
  · exact congrArg (fun x : ℕ × ℕ => x.2) h

/-- The numeral of every actual table member decodes to a valid source word. -/
theorem computed_member_valid (B : CertifiedProfile A) (v : ComputedMember B) :
    SourceFillingValid B.shape n B.heights (num v.val) := by
  obtain ⟨P, member, code⟩ := (compiled_family_is_source B.shape n B.heights v.val B.valid).1 v.property
  have valid := recursive_family_valid B.shape n B.heights P member
  intro j i hi
  have same : rowAt (num v.val) j.val i = rowAt P j.val i := by
    simp only [rowAt, value, eval_entry, eval_numeral, code]
  rw [same]
  exact valid j i hi

/-- Translate the original global ordinal back to its original row and
certify its membership in the prescribed fibre. -/
def decodeComputedRows (B : CertifiedProfile A) (v : ComputedMember B) : PrefixFilling A :=
  fun j i =>
    let j' := j.cast B.columns_eq.symm
    have back : j'.cast B.columns_eq = j := Fin.ext rfl
    have hi : i.val < heightAtCode B.heights j'.val := by
      rw [B.height_eq j', back]
      exact i.isLt
    have good := computed_member_valid B v j' i.val hi
    let a : Fin n := ⟨rowAt (num v.val) j'.val i.val, good.1⟩
    have test : rowColour B.shape a.val = columnColour B.shape j'.val := good.2
    ⟨A.enumeration.symm a, by simpa only [back] using (B.fibre_test j' a).1 test⟩

theorem read_decoded_computed_row (B : CertifiedProfile A) (v : ComputedMember B)
    (j : Fin B.shape.columns) (i : Fin (heightAtCode B.heights j.val)) :
    rowAt (num v.val) j.val i.val =
      (A.enumeration (decodeComputedRows B v (j.cast B.columns_eq) (i.cast (B.height_eq j))).val).val := by
  simp only [decodeComputedRows, Equiv.apply_symm_apply, Fin.val_cast]

/-- Encode an arbitrary original source filling using the same global
row numbers as the computed family. -/
def sourcePrefixWord (B : CertifiedProfile A) (V : PrefixFilling A) : PTm 0 :=
  vectorCode fun j : Fin B.shape.columns =>
    vectorCode fun i : Fin (heightAtCode B.heights j.val) =>
      num (A.enumeration (V (j.cast B.columns_eq) (i.cast (B.height_eq j))).val).val

theorem read_source_prefix_word (B : CertifiedProfile A) (V : PrefixFilling A)
    (j : Fin B.shape.columns) (i : Fin (heightAtCode B.heights j.val)) :
    rowAt (sourcePrefixWord B V) j.val i.val =
      (A.enumeration (V (j.cast B.columns_eq) (i.cast (B.height_eq j))).val).val := by
  let rows (j : Fin B.shape.columns) (i : Fin (heightAtCode B.heights j.val)) : PTm 0 :=
    num (A.enumeration (V (j.cast B.columns_eq) (i.cast (B.height_eq j))).val).val
  let col (j : Fin B.shape.columns) := vectorCode (rows j)
  have outer : ([] : List (Fm PTm 0)) ⊢[PRAAx] entry (vectorCode col) (num j.val) ≐ col j :=
    vector_entry col j
  have inner : ([] : List (Fm PTm 0)) ⊢[PRAAx] entry (col j) (num i.val) ≐ rows j i :=
    vector_entry (rows j) i
  exact (StandardArithmetic.eval_eq assignment
    ((entry_congr outer (.eqRefl (num i.val))).eqTrans inner)).trans (eval_numeral _ _)

theorem source_prefix_word_valid (B : CertifiedProfile A) (V : PrefixFilling A) :
    SourceFillingValid B.shape n B.heights (sourcePrefixWord B V) := by
  intro j i hi
  let a := A.enumeration (V (j.cast B.columns_eq) ((⟨i, hi⟩ : Fin (heightAtCode B.heights j.val)).cast
    (B.height_eq j))).val
  have read : rowAt (sourcePrefixWord B V) j.val i = a.val :=
    read_source_prefix_word B V j ⟨i, hi⟩
  rw [read]
  refine ⟨a.isLt, (B.fibre_test j a).2 ?_⟩
  simpa only [a, Equiv.symm_apply_apply] using
    (V (j.cast B.columns_eq) ((⟨i, hi⟩ : Fin (heightAtCode B.heights j.val)).cast (B.height_eq j))).property

noncomputable section

private theorem cast_prefixMinor (R : Type) [CommRing R] {h H : ℕ}
    (eq : h = H) (f : Fin H → ℕ) :
    prefixMinor R f = prefixMinor R (fun i : Fin h => f (i.cast eq)) := by
  cases eq
  rfl

/-- The literal diagram source product renames to the product of the
same prefix entries in a computed global row word. -/
theorem prefix_product_of_word (R : Type) [CommRing R] (B : CertifiedProfile A)
    (P : PTm 0) (V : PrefixFilling A)
    (read : ∀ (j : Fin B.shape.columns) (i : Fin (heightAtCode B.heights j.val)),
      rowAt P j.val i.val =
        (A.enumeration (V (j.cast B.columns_eq) (i.cast (B.height_eq j))).val).val) :
    MvPolynomial.rename (globalLabel A) (prefixMinorProduct R A V) = sourceProduct R B.shape B.heights P := by
  classical
  let e : Fin B.shape.columns ≃ Fin m := finCongr B.columns_eq
  let f (j : Fin m) (i : Fin (A.heights j)) := (A.enumeration (V j i).val).val
  have rename_prod :
      MvPolynomial.rename (globalLabel A) (prefixMinorProduct R A V) =
        ∏ j : Fin m, prefixMinor R (f j) := by
    rw [prefixMinorProduct, map_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [AlgHom.map_det]
    congr 1
    apply Matrix.ext
    intro i k
    exact MvPolynomial.rename_X (globalLabel A) ((V j i).val, k.val)
  rw [rename_prod, ← e.prod_comp (fun j => prefixMinor R (f j))]
  unfold sourceProduct
  apply Finset.prod_congr rfl
  intro j _
  refine (cast_prefixMinor R (B.height_eq j) (f (e j))).trans ?_
  congr 1
  funext i
  exact (read j i).symm

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramComputedRows
