import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalInterlacingDistinct
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingDecodedProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingLinearStep

/-! # Independence and conditional spanning for the computed source family -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRecursiveSourceProducts

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalBorderingColumns (columnCount shorterHeight shorterHeights)
open TerminalBorderingReading (heightValue)
open TerminalBorderingFillings (borderFilling)
open TerminalBorderingFillingReading (read_restoreLocal)
open TerminalBorderingLeadingTerm (prefixMinor HasLeadingTerm rowExpansion columnOrder)
open TerminalBorderingExponentReading (borderExponent)
open TerminalBorderingDecodedProduct (decoded_border_product_coefficient)
open TerminalInterlacingDistinct (branch_exponent_injective)
open TerminalBorderingLinearStep (independent_of_border_steps span_of_border_steps)
open TerminalRecursiveSourceFamily
  (SourceShape assignment value heightAtCode rowAt sourceProfile Branch branchWord restoredRows
  recursiveFamily emptyFilling SourceFillingValid recursive_family_valid
  source_column_count source_height shorter_height_code restored_row_at HeightWithin shorter_heights_within)

open scoped Fm BigOperators

set_option autoImplicit false
set_option maxHeartbeats 100000

noncomputable section

variable (R : Type) [CommRing R]

/-- The original prefix minor product read from a global-row filling word. -/
def sourceProduct (S : SourceShape) (H P : PTm 0) :
    MvPolynomial (ℕ × ℕ) R :=
  ∏ j : Fin S.columns, prefixMinor R (fun i : Fin (heightAtCode H j.val) => rowAt P j.val i.val)

private def skipRow (x a : ℕ) : {b : ℕ // b ≠ x} :=
  ⟨if a < x then a else a + 1, by split <;> omega⟩

private theorem skipRow_injective (x : ℕ) : Function.Injective (skipRow x) := by
  intro a b eq
  have h := congrArg Subtype.val eq
  dsimp [skipRow] at h
  split at h <;> split at h <;> omega

/-- Identify the variables of the smaller array with the variables other than row `x`. -/
def skipVariable (x : ℕ) (v : ℕ × ℕ) :
    {a : ℕ // a ≠ x} × ℕ := (skipRow x v.1, v.2)

private theorem skipVariable_injective (x : ℕ) : Function.Injective (skipVariable x) := by
  intro a b h
  have hRow := congrArg (fun v : {a : ℕ // a ≠ x} × ℕ => v.1) h
  have hColumn := congrArg (fun v : {a : ℕ // a ≠ x} × ℕ => v.2) h
  exact Prod.ext ((skipRow_injective x) hRow) hColumn

private theorem prefixMinor_reindex {Row : Type} {h H : ℕ} (eq : h = H) (f : ℕ → Row) :
    prefixMinor R (fun i : Fin h => f i.val) = prefixMinor R (fun i : Fin H => f i.val) := by
  cases eq
  rfl

private theorem rename_prefixMinor {h : ℕ} (x : ℕ) (f : Fin h → ℕ) :
    MvPolynomial.rename (skipVariable x) (prefixMinor R f) =
      prefixMinor R (fun i => skipRow x (f i)) := by
  unfold prefixMinor
  rw [AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact MvPolynomial.rename_X (R := R) (skipVariable x) (f i, j.val)

/-- The computed border has the short product in the variables of rows
below the eliminated global ordinal. -/
theorem leading_source_border (S : SourceShape) (r : ℕ) (H P : PTm 0)
    (w : PTm 0)
    (valid : SourceFillingValid S r (shorterHeights (sourceProfile S r H) w) P) :
    HasLeadingTerm
      (rowExpansion r (sourceProduct R S H (borderFilling (sourceProfile S r H) w (restoredRows S r) P)))
      (borderExponent (sourceProfile S r H) w assignment)
      (MvPolynomial.rename (skipVariable r)
        (sourceProduct R S (shorterHeights (sourceProfile S r H) w) P)) := by
  classical
  let p := sourceProfile S r H
  let H' := shorterHeights p w
  let Q := borderFilling p w (restoredRows S r) P
  let e : Fin (value (columnCount p)) ≃ Fin S.columns := finCongr (source_column_count S r H)
  have col_val (j : Fin (value (columnCount p))) : (e j).val = j.val := rfl
  let T (j : Fin (value (columnCount p))) (i : Fin (value (shorterHeight p w (num j.val)))) :
      {a : ℕ // a ≠ r} := skipRow r (rowAt P j.val i.val)
  have coefficient : HasLeadingTerm (rowExpansion r (∏ j : Fin (value (columnCount p)),
      prefixMinor R (fun i : Fin (heightValue p assignment j.val) => rowAt Q j.val i.val)))
      (borderExponent p w assignment) (∏ j : Fin (value (columnCount p)), prefixMinor R (T j)) := by
    refine decoded_border_product_coefficient (R := R) p w (restoredRows S r) P
      assignment r (fun _ a => a) T ?_ ?_
    · intro j i
      have rowVal : termValue (entry (restoredRows S r) (num j.val)) assignment = r :=
        restored_row_at S r (e j)
      have old : rowAt P j.val i.val < r := (valid (e j) i.val (by
        change i.val < heightAtCode H' j.val
        rw [shorter_height_code p w j.isLt]
        exact i.isLt)).1
      rw [read_restoreLocal, rowVal]
      have le : ¬r ≤ termValue (entry (entry P (num j.val)) (num i.val)) assignment := Nat.not_le_of_gt old
      simp only [le, if_false, Nat.add_zero, T, skipRow, old, if_true]
      rfl
    · intro j _
      exact restored_row_at S r (e j)
  have above :
      (∏ j : Fin (value (columnCount p)), prefixMinor R (fun i : Fin (heightValue p assignment j.val) =>
        rowAt Q j.val i.val)) = sourceProduct R S H Q := by
    unfold sourceProduct
    calc
      _ = ∏ j : Fin (value (columnCount p)), prefixMinor R (fun i : Fin (heightAtCode H (e j).val) =>
          rowAt Q (e j).val i.val) := by
        apply Finset.prod_congr rfl
        intro j _
        simp only [col_val]
        exact prefixMinor_reindex R (source_height S r H j.val) (rowAt Q j.val)
      _ = _ := e.prod_comp (fun j => prefixMinor R
        (fun i : Fin (heightAtCode H j.val) => rowAt Q j.val i.val))
  have below :
      (∏ j : Fin (value (columnCount p)), prefixMinor R (T j)) =
        MvPolynomial.rename (skipVariable r) (sourceProduct R S H' P) := by
    unfold sourceProduct
    rw [map_prod]
    calc
      _ = ∏ j : Fin (value (columnCount p)), MvPolynomial.rename (skipVariable r)
          (prefixMinor R (fun i : Fin (heightAtCode H' (e j).val) => rowAt P (e j).val i.val)) := by
        apply Finset.prod_congr rfl
        intro j _
        simp only [col_val, rename_prefixMinor]
        exact prefixMinor_reindex R (shorter_height_code p w (j := j.val) j.isLt).symm
          (fun i => skipRow r (rowAt P j.val i))
      _ = _ := e.prod_comp (fun j => MvPolynomial.rename (skipVariable r)
        (prefixMinor R (fun i : Fin (heightAtCode H' j.val) => rowAt P j.val i.val)))
  change HasLeadingTerm (rowExpansion r (∏ j : Fin (value (columnCount p)),
    prefixMinor R (fun i : Fin (heightValue p assignment j.val) => rowAt Q j.val i.val))) _
    (∏ j : Fin (value (columnCount p)), prefixMinor R (T j)) at coefficient
  rw [above, below] at coefficient
  exact coefficient

abbrev FamilyMember (S : SourceShape) (n : ℕ) (H : PTm 0) :=
  {P : PTm 0 // P ∈ recursiveFamily S n H}

theorem empty_product (S : SourceShape) (H P : PTm 0)
    (zero : ∀ j : Fin S.columns, heightAtCode H j.val = 0) :
    sourceProduct R S H P = 1 := by
  unfold sourceProduct
  apply Finset.prod_eq_one
  intro j _
  rw [prefixMinor_reindex R (zero j) (rowAt P j.val)]
  exact Matrix.det_isEmpty

/-- The products of the actual recursive members are linearly independent. -/
theorem recursive_family_independent (S : SourceShape) (n : ℕ) (H : PTm 0) :
    LinearIndependent R (fun i : FamilyMember S n H => sourceProduct R S H i.val) := by
  classical
  induction n generalizing H with
  | zero =>
    by_cases zero : ∀ j : Fin S.columns, heightAtCode H j.val = 0
    · refine linearIndependent_iff'.mpr fun t a h i hi => ?_
      have only (j : FamilyMember S 0 H) : j = i := by
        apply Subtype.ext
        have hj := j.property
        have hp := i.property
        simp [recursiveFamily, zero] at hj hp
        exact hj.trans hp.symm
      have single : t = {i} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ => only j⟩
      rw [single, Finset.sum_singleton, empty_product R S H i.val zero] at h
      simpa using congrArg (MvPolynomial.coeff 0) h
    · have : IsEmpty (FamilyMember S 0 H) := ⟨fun i => by
        have hi := i.property
        simp [recursiveFamily, zero] at hi⟩
      exact linearIndependent_empty_type
  | succ r ih =>
    let p := sourceProfile S r H
    let w (b : Branch p) := branchWord p b
    let h (b : Branch p) := shorterHeights p (w b)
    let I (b : Branch p) := FamilyMember S r (h b)
    let lift (b : Branch p) (i : I b) := borderFilling p (w b) (restoredRows S r) i.val
    let q (b : Branch p) (i : I b) := MvPolynomial.rename (skipVariable r) (sourceProduct R S (h b) i.val)
    have childIndependent (b : Branch p) : LinearIndependent R (q b) := by
      let f := (MvPolynomial.rename (R := R) (skipVariable r)).toLinearMap
      have fi : Function.Injective f := MvPolynomial.rename_injective _ (skipVariable_injective r)
      exact (ih (h b)).map' f (LinearMap.ker_eq_bot.mpr fi)
    have lead (b : Branch p) (i : I b) :
        HasLeadingTerm (rowExpansion r (sourceProduct R S H (lift b i)))
          (borderExponent p (w b) assignment) (q b i) :=
      leading_source_border R S r H i.val (w b) (recursive_family_valid S r (h b) i.val i.property)
    have independent := independent_of_border_steps (branch_exponent_injective p) lead childIndependent
    have branches (i : FamilyMember S (r + 1) H) :
        ∃ j : Sigma I, lift j.fst j.snd = i.val := by
      have mem : i.val ∈ recursiveFamily S (r + 1) H := i.property
      change i.val ∈ (List.finRange (value (TerminalInterlacingWords.interlacingCount p))).flatMap
        (fun b => (recursiveFamily S r (h b)).map (borderFilling p (w b) (restoredRows S r))) at mem
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp mem
      obtain ⟨P, hP, hLift⟩ := List.mem_map.mp hb
      exact ⟨⟨b, ⟨P, hP⟩⟩, hLift⟩
    choose select hSelect using branches
    have injective : Function.Injective select := by
      intro i j hEq
      exact Subtype.ext ((hSelect i).symm.trans (hEq ▸ hSelect j))
    have hi := independent.comp select injective
    simpa only [Function.comp_def, hSelect] using hi

/-- The algebraic source facts required for spanning at every row stage. -/
structure SourceCoefficientReduction (S : SourceShape) where
  space : ℕ → PTm 0 → Submodule R (MvPolynomial (ℕ × ℕ) R)
  base : ∀ H, HeightWithin S H → space 0 H ≤ Submodule.span R
    (Set.range fun i : FamilyMember S 0 H => sourceProduct R S H i.val)
  members : ∀ n H P, HeightWithin S H → SourceFillingValid S n H P → sourceProduct R S H P ∈ space n H
  lower : ∀ r H f, HeightWithin S H → f ∈ space (r + 1) H → f ≠ 0 →
    let p := sourceProfile S r H
    ∃ b : Branch p,
      columnOrder.degree (rowExpansion r f) = borderExponent p (branchWord p b) assignment ∧
      columnOrder.leadingCoeff (rowExpansion r f) ∈
        Submodule.map (MvPolynomial.rename (R := R) (skipVariable r)).toLinearMap
          (space r (shorterHeights p (branchWord p b)))

/-- The exact recursive output spans when the source supplies its
base case and highest-coefficient reduction. -/
theorem recursive_family_spans (S : SourceShape) (A : SourceCoefficientReduction R S) (n : ℕ) (H : PTm 0)
    (within : HeightWithin S H) :
    A.space n H ≤ Submodule.span R (Set.range fun i : FamilyMember S n H => sourceProduct R S H i.val) := by
  classical
  induction n generalizing H with
  | zero => exact A.base H within
  | succ r ih =>
    let p := sourceProfile S r H
    let w (b : Branch p) := branchWord p b
    let h (b : Branch p) := shorterHeights p (w b)
    let I (b : Branch p) := FamilyMember S r (h b)
    let lift (b : Branch p) (i : I b) := borderFilling p (w b) (restoredRows S r) i.val
    let q (b : Branch p) (i : I b) := MvPolynomial.rename (skipVariable r) (sourceProduct R S (h b) i.val)
    have lead (b : Branch p) (i : I b) :
        HasLeadingTerm (rowExpansion r (sourceProduct R S H (lift b i)))
          (borderExponent p (w b) assignment) (q b i) :=
      leading_source_border R S r H i.val (w b) (recursive_family_valid S r (h b) i.val i.property)
    have lifted (b : Branch p) (i : I b) : lift b i ∈ recursiveFamily S (r + 1) H := by
      rw [recursiveFamily]
      exact List.mem_flatMap.mpr ⟨b, by simp, List.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
    have reduce (f : MvPolynomial (ℕ × ℕ) R) (hf : f ∈ A.space (r + 1) H) (ne : f ≠ 0) :
        ∃ b : Branch p, columnOrder.degree (rowExpansion r f) = borderExponent p (w b) assignment ∧
          columnOrder.leadingCoeff (rowExpansion r f) ∈ Submodule.span R (Set.range (q b)) := by
      obtain ⟨b, exponent, child⟩ := A.lower r H f within hf ne
      refine ⟨b, exponent, ?_⟩
      have enlarged := Submodule.map_mono (f := (MvPolynomial.rename (R := R)
        (skipVariable r)).toLinearMap) (ih (h b) (shorter_heights_within S r H (w b) within)) child
      rw [Submodule.map_span] at enlarged
      have image_eq :
          (fun z => MvPolynomial.rename (skipVariable r) z) ''
            Set.range (fun i : I b => sourceProduct R S (h b) i.val) = Set.range (q b) := by
        ext z
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨_, ⟨i, rfl⟩, rfl⟩
      change columnOrder.leadingCoeff (rowExpansion r f) ∈ Submodule.span R
        ((fun z => MvPolynomial.rename (skipVariable r) z) ''
          Set.range (fun i : I b => sourceProduct R S (h b) i.val)) at enlarged
      rwa [image_eq] at enlarged
    have span := span_of_border_steps lead (fun b i => A.members _ _ _ within
      (recursive_family_valid S (r + 1) H (lift b i) (lifted b i))) reduce
    refine span.trans (Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨lift i.fst i.snd, lifted i.fst i.snd⟩, rfl⟩

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRecursiveSourceProducts
