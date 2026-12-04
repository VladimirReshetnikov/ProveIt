import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceBorelLeadingCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceBorelDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceBorelRows
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceBorelWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceFamilyTableProducts

/-!
# Source coefficient descent for the actual Borel semi-invariants

At stage `r` use the original semi-invariants supported on row ordinals
below `r`. The leading coefficient in the removed last row has the
original shorter weight, and its surviving variables lie in the
smaller source row set.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorelCoefficient

open_ipra exports
open MvPolynomial
open TerminalBorderingColumns (shorterHeights)
open TerminalBorderingLeadingTerm (columnOrder rowExpansion)
open TerminalSourceBorel (nabla mem_nabla prefixProduct_mem_nabla)
open TerminalSourceBorelRows (eraseRows keptPolynomials mem_keptPolynomials
  nabla_of_colour_agree rename_mem_nabla erase_rename leadingCoeff_kept
  prefixMinor_kept erased_all_constant)
open TerminalSourceBorelLeadingCoefficient (leadingCoeff_mem_nabla)
open TerminalSourceBorelDegree (degree_rowExpansion_le_difference)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalSourceBorelWeights (sourceWeight source_weight_at source_branch_weight)
open TerminalRecursiveSourceFamily (SourceShape SourceFillingValid HeightWithin rowColour columnColour
  rowAt heightAtCode sourceProfile branchWord recursiveFamily emptyFilling recursive_family_valid
  value assignment)
open TerminalRecursiveSourceProducts (SourceCoefficientReduction FamilyMember sourceProduct skipVariable empty_product)
open TerminalSourceFamilyShapeReading (ProfileValid packedShape packedHeight)
open TerminalSourceFamilyTable (familyAt)
open TerminalSourceFamilyStageReading (WordMember)
open TerminalSourceFamilyTableProducts (compiled_family_spans compiled_family_is_source)

open scoped BigOperators Fm

set_option autoImplicit false
set_option maxHeartbeats 320000

noncomputable section

variable (R : Type) [CommRing R]

/-- The original semi-invariants, using only the rows present at this stage. -/
def sourceSpace (S : SourceShape) (n : ℕ) (H : PTm 0) : Submodule R (MvPolynomial (ℕ × ℕ) R) :=
  nabla R (rowColour S) (sourceWeight S H) ⊓ keptPolynomials R (fun a : ℕ => a < n)

private def skipRow (r a : ℕ) : {z : ℕ // z ≠ r} := (skipVariable r (a, 0)).1

private def unskip (r : ℕ) (a : {z : ℕ // z ≠ r}) : ℕ :=
  if a.val < r then a.val else a.val - 1

private theorem skipRow_val (r a : ℕ) : (skipRow r a).val = if a < r then a else a + 1 := rfl

private theorem skip_unskip (r : ℕ) (a : {z : ℕ // z ≠ r}) : skipRow r (unskip r a) = a := by
  apply Subtype.ext
  rw [skipRow_val, unskip]
  rcases lt_or_gt_of_ne a.property with below | above
  · simp [below]
  · have notBelow : ¬a.val < r := not_lt_of_ge above.le
    have prevGe : r ≤ a.val - 1 := by omega
    rw [if_neg notBelow, if_neg (not_lt_of_ge prevGe), Nat.sub_add_cancel (by omega)]

private theorem unskip_below (r : ℕ) (a : {z : ℕ // z ≠ r}) : unskip r a < r ↔ a.val < r := by
  have different := a.property
  unfold unskip
  split <;> omega

private theorem skipRow_below (r a : ℕ) (ha : a < r) : (skipRow r a).val = a := by
  rw [skipRow_val, if_pos ha]

/-- A semi-invariant in the surviving rows is the renaming of the
corresponding polynomial on global row ordinals below `r`. -/
private theorem coefficient_in_child (S : SourceShape) (r : ℕ) (H : PTm 0)
    (G : MvPolynomial ({z : ℕ // z ≠ r} × ℕ) R)
    (hg : G ∈ nabla R (rowColour S ∘ Subtype.val) (sourceWeight S H))
    (fixed : eraseRows R (fun a : {z : ℕ // z ≠ r} => a.val < r) G = G) :
    G ∈ Submodule.map (rename (R := R) (skipVariable r)).toLinearMap (sourceSpace R S r H) := by
  let g := rename (fun v : {z : ℕ // z ≠ r} × ℕ => (unskip r v.1, v.2)) G
  have fixed' : eraseRows R (fun a : ℕ => a < r) g = g := by
    exact (erase_rename (fun a : {z : ℕ // z ≠ r} => a.val < r)
      (fun a : ℕ => a < r) (unskip r) (unskip_below r) G).trans (congrArg _ fixed)
  have prior : g ∈ nabla R (fun a => rowColour S (skipRow r a).val) (sourceWeight S H) :=
    rename_mem_nabla (unskip r) (fun a => by rw [skip_unskip]; rfl) hg
  have changed : g ∈ nabla R (rowColour S) (sourceWeight S H) :=
    nabla_of_colour_agree (fun a : ℕ => a < r) fixed'
      (fun a ha => congrArg (rowColour S) (skipRow_below r a ha)) prior
  apply Submodule.mem_map.mpr
  refine ⟨g, ⟨changed, (mem_keptPolynomials _ _).2 fixed'⟩, ?_⟩
  change rename (skipVariable r) g = G
  unfold g
  rw [rename_rename]
  have comp : (skipVariable r ∘ (fun v : {z : ℕ // z ≠ r} × ℕ => (unskip r v.1, v.2))) = id := by
    funext v
    exact Prod.ext (skip_unskip r v.1) rfl
  rw [comp, rename_id_apply]

theorem source_product_mem_space (S : SourceShape) (n : ℕ) (H P : PTm 0)
    (h : SourceFillingValid S n H P) : sourceProduct R S H P ∈ sourceSpace R S n H := by
  constructor
  · exact prefixProduct_mem_nabla
      (fun j : Fin S.columns => columnColour S j.val)
      (fun j => heightAtCode H j.val) (fun j i => rowAt P j.val i.val)
      (fun j i => (h j i.val i.isLt).2)
  · apply (mem_keptPolynomials (fun a : ℕ => a < n) _).2
    rw [sourceProduct, map_prod]
    exact Finset.prod_congr rfl fun j _ => prefixMinor_kept _ (fun i => (h j i.val i.isLt).1)

private theorem empty_source_spanned (S : SourceShape) (H : PTm 0) :
    sourceSpace R S 0 H ≤ Submodule.span R
      (Set.range fun i : FamilyMember S 0 H => sourceProduct R S H i.val) := by
  classical
  intro f hf
  have fixed : eraseRows R (fun a : ℕ => a < 0) f = f :=
    (mem_keptPolynomials _ _).1 hf.2
  obtain ⟨a, rfl⟩ := erased_all_constant (fun a : ℕ => a < 0) Nat.not_lt_zero fixed
  by_cases zeroHeight : ∀ j : Fin S.columns, heightAtCode H j.val = 0
  · have mem : emptyFilling S ∈ recursiveFamily S 0 H := by simp [recursiveFamily, zeroHeight]
    have unitMem :
        (1 : MvPolynomial (ℕ × ℕ) R) ∈ Submodule.span R
          (Set.range fun i : FamilyMember S 0 H => sourceProduct R S H i.val) := by
      rw [← empty_product R S H (emptyFilling S) zeroHeight]
      exact Submodule.subset_span ⟨⟨emptyFilling S, mem⟩, rfl⟩
    simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one] using
      Submodule.smul_mem _ a unitMem
  · obtain ⟨j, positive⟩ := not_forall.mp zeroHeight
    have hi : 0 < heightAtCode H j.val := Nat.pos_of_ne_zero positive
    let v := (columnColour S j.val, 0)
    have weight_pos : 0 < sourceWeight S H v := by
      change 0 < sourceWeight S H (columnColour S j.val, 0)
      rw [source_weight_at]
      have one : (if columnColour S j.val = columnColour S j.val ∧ 0 < heightAtCode H j.val then 1 else 0) = 1 :=
        by simp [hi]
      have le := Finset.single_le_sum (f := fun j' => if columnColour S j' = columnColour S j.val ∧
        0 < heightAtCode H j' then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr j.isLt)
      omega
    have weight_zero : ((sourceWeight S H).prod fun _ k => (0 : R) ^ k) = 0 := by
      unfold Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr weight_pos.ne') (zero_pow weight_pos.ne')
    have nab : C a ∈ nabla R (rowColour S) (sourceWeight S H) := hf.1
    have equation := mem_nabla.mp nab R (fun _ => 0) (fun _ => 0)
    have az : a = 0 := by simpa [weight_zero] using equation
    simp [az]

/-- The original Borel source space supplies the checked source
coefficient reduction for the exact recursive family. -/
def sourceCoefficientReduction (S : SourceShape) : SourceCoefficientReduction R S where
  space := sourceSpace R S
  base H _ := empty_source_spanned R S H
  members n H P _ valid := source_product_mem_space R S n H P valid
  lower r H f within hf _ := by
    let γ := columnOrder.degree (rowExpansion r f)
    have fixed : eraseRows R (fun a : ℕ => a < r + 1) f = f :=
      (mem_keptPolynomials _ _).1 hf.2
    obtain ⟨b, exponent, weight⟩ := source_branch_weight S r H within γ
      (degree_rowExpansion_le_difference (x := r) (c := rowColour S) hf.1)
    let H' := shorterHeights (sourceProfile S r H) (branchWord (sourceProfile S r H) b)
    have next : f ∈ nabla R (rowColour S) (γ.mapDomain (fun i : ℕ => (rowColour S r, i)) +
        sourceWeight S H') := by
      rw [← weight]
      exact hf.1
    have coeff := leadingCoeff_mem_nabla (x := r) next
    have retained := leadingCoeff_kept (fun a : ℕ => a < r + 1) r (Nat.lt_succ_self r) fixed
    have below : eraseRows R (fun a : {z : ℕ // z ≠ r} => a.val < r)
        (columnOrder.leadingCoeff (rowExpansion r f)) = columnOrder.leadingCoeff (rowExpansion r f) := by
      have same :
          eraseRows R (fun a : {z : ℕ // z ≠ r} => a.val < r) =
            eraseRows R (fun a : {z : ℕ // z ≠ r} => a.val < r + 1) := by
        apply algHom_ext
        intro v
        by_cases kept : v.1.val < r
        · simp only [eraseRows, aeval_X, if_pos kept, if_pos (Nat.lt_succ_of_lt kept)]
        · have diff := v.1.property
          have excluded : ¬v.1.val < r + 1 := by omega
          simp only [eraseRows, aeval_X, if_neg kept, if_neg excluded]
      rw [same]
      exact retained
    exact ⟨b, exponent.symm, coefficient_in_child R S r H' _ coeff below⟩

/-- The compiled family spans the actual original source semi-invariant
space for every certified profile. -/
theorem compiled_family_spans_source_space (S : SourceShape) (r : ℕ) (H : PTm 0)
    (h : ProfileValid S H) :
    sourceSpace R S r H ≤ Submodule.span R (Set.range
      fun i : {v // WordMember TerminalRecursiveSourceFamily.assignment
        (familyAt (packedShape S) (num r) (packedHeight S H)) v} =>
        sourceProduct R S H (num i.val)) :=
  compiled_family_spans R S (sourceCoefficientReduction R S) r H h

/-- The span of the actual computed members equals the original Borel
semi-invariants in the available rows. -/
theorem compiled_family_span_eq_source_space (S : SourceShape) (r : ℕ) (H : PTm 0)
    (h : ProfileValid S H) :
    Submodule.span R (Set.range
      fun i : {v // WordMember assignment
        (familyAt (packedShape S) (num r) (packedHeight S H)) v} =>
        sourceProduct R S H (num i.val)) = sourceSpace R S r H := by
  apply _root_.le_antisymm _ (compiled_family_spans_source_space R S r H h)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨P, pMem, eq⟩ := (compiled_family_is_source S r H i.val h).1 i.property
  have valid := recursive_family_valid S r H P pMem
  apply source_product_mem_space
  intro j t ht
  have read : rowAt (num i.val) j.val t = rowAt P j.val t := by
    unfold rowAt
    simp only [value, eval_entry, eval_numeral, eq]
  rw [read]
  exact valid j t ht

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorelCoefficient
