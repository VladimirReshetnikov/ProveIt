import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthSelectedDeterminant
import IPRADerivations.Foundations.BoundedSyntax

/-!
# A finite quotient witness for the Hecke minor

Multiply the selected determinant vector by the packed quotient
candidate at the same residue precision. Compare every coordinate
with the scalar target times the original unit vector.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthQuotientWitness

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula bit bit_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open StandardArithmetic (eval_eq_single holds_lt eval_shift eval_var eval_zero)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (eval_entry)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open TerminalJetResidueProducts (productCoordinate eval_product_coordinate)
open HeckeColengthPackedMinor
  (modulus width order unitWord augmentedCell augmented_cell_at read_augmented_coordinate subst_augmentedCell)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra
  (productVector subst_productVector product_vector_reads_mul readResidueVector product_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def agreementSyntax (A B D : PTm k) : BFm k :=
  .all D (.eq (entry (Syn.shift A) (var 0)) (entry (Syn.shift B) (var 0)))

private def vectorAgreement (A B D : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift D) ⟶ (entry (Syn.shift A) (var 0) ≐ entry (Syn.shift B) (var 0)))

/-- Compare each canonical residue coordinate at the stated width. -/
def vectorAgreementBit (A B D : PTm k) : PTm k :=
  bit (agreementSyntax (var 0) (var 1) (var 2)) ![A,B,D]

ipra_subst vectorAgreementBit [bit_subst]

theorem vector_agreement_reflect (A B D : PTm k) : Γ ⊢[PRAAx]
    Fm.iff (vectorAgreementBit A B D ≐ one) (vectorAgreement A B D) := by
  simpa only [vectorAgreementBit, vectorAgreement, agreementSyntax, formula,
    Fm.subst_all, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, Syn.subst_var,
    Syn.up_zero, Syn.up_succ, Foundations.BoundedFormulas.subst_up_shift',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    bounded_reflection (Γ := Γ) (agreementSyntax (var 0) (var 1) (var 2)) ![A,B,D]

theorem vector_agreement_at (A B D l : PTm k)
    (h : Γ ⊢[PRAAx] vectorAgreementBit A B D ≐ one) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry A l ≐ entry B l := by
  have hi : Γ ⊢[PRAAx] lt l D ⟶ (entry A l ≐ entry B l) := by
    ipra_simpa_inst [vectorAgreement, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry] using
      Prf.allE l ((vector_agreement_reflect A B D).iffMp h)
  exact hi.impE hl

theorem read_vector_agreement (A B D : PTm k) (e : Fin k → ℕ) :
    termValue (vectorAgreementBit A B D) e = 1 ↔
      ∀ l : Fin (termValue D e),
        termValue (entry A (num l.val)) e = termValue (entry B (num l.val)) e := by
  have h := naturalTerms_sound (vector_agreement_reflect (Γ := []) A B D) e (by simp)
  have reflected : termValue (vectorAgreementBit A B D) e = termValue one e ↔
      naturalTerms.Holds (vectorAgreement A B D) e := ⟨h.1, h.2⟩
  rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e] at reflected
  refine reflected.trans ?_
  change ((∀ i : ℕ, naturalTerms.Holds (lt (var 0) (Syn.shift D)) (Fin.cases i e) →
    termValue (entry (Syn.shift A) (var 0)) (Fin.cases i e) =
      termValue (entry (Syn.shift B) (var 0)) (Fin.cases i e)) ↔ _)
  simp only [holds_lt, eval_entry, eval_shift, eval_var, Fin.cases_zero, eval_numeral]
  exact ⟨fun g l => g l.val l.isLt, fun g l hl => g ⟨l, hl⟩⟩

/-- The first appended identity cell contains the scalar target times
the unit. -/
abbrev scaledUnit (P a : PTm k) : PTm k := augmentedCell P a zero (order P)

/-- The left side is multiplied by the packed candidate using the
same tensor as the determinant fold. -/
abbrev quotientProduct (P C A W : PTm k) : PTm k :=
  productVector (modulus P) (productTable P C) (width P) A
    (residueWordVector (modulus P) (width P) W)

/-- Check the quotient equation, with the determinant vector supplied
as `A` and the exact scalar target supplied as `a`. -/
def quotientWitnessBit (P C A a W : PTm k) : PTm k :=
  vectorAgreementBit (quotientProduct P C A W) (scaledUnit P a) (width P)

ipra_subst quotientWitnessBit [quotientProduct, scaledUnit, residueWordVector,
  TerminalRowMultiplicity.subst_digitRows, subst_productVector, subst_augmentedCell,
  subst_productTable, subst_vectorAgreementBit, subst_fstT, subst_sndT]

/-- A passing witness proves the literal equation at each basis
coordinate in iPRA. -/
theorem quotient_witness_at (P C A a W l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P))
    (h : Γ ⊢[PRAAx] quotientWitnessBit P C A a W ≐ one) :
    Γ ⊢[PRAAx] entry (quotientProduct P C A W) l ≐ entry (scaledUnit P a) l :=
  vector_agreement_at _ _ _ _ h hl

private theorem read_scaled_unit_at (P a : PTm k) (e : Fin k → ℕ)
    (hq : 0 < termValue (modulus P) e) (l : Fin (termValue (width P) e)) :
    termValue (entry (scaledUnit P a) (num l.val)) e =
      (termValue a e * ((termValue (unitWord P) e / (termValue (modulus P) e)^l.val) %
        termValue (modulus P) e)) % termValue (modulus P) e := by
  rw [eval_eq_single e ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using l.isLt))
    (augmented_cell_at P a zero (order P) (num l.val) Prf.hyp0),
    read_augmented_coordinate _ _ _ _ _ e hq]
  simp only [Nat.lt_irrefl, if_false, eval_zero, Nat.sub_self, if_true, eval_numeral]

theorem read_scaled_unit {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (a : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1) :
    readResidueVector φ (scaledUnit P a) (width P) basis = φ (termValue a e) := by
  unfold readResidueVector at hUnit ⊢
  simp_rw [HeckeColengthSelectedDeterminant.read_residue_word_vector_at _ _ _ e hq] at hUnit
  simp_rw [read_scaled_unit_at P a e hq, ZMod.natCast_mod, Nat.cast_mul, map_mul, _root_.mul_assoc]
  rw [← Finset.mul_sum, hUnit, mul_one]

/-- Soundness of the same finite coordinate test in any residue
algebra realizing the literal tensor and unit. -/
theorem quotient_witness_sound {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C A a W : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (h : termValue (quotientWitnessBit P C A a W) e = 1) :
    readResidueVector φ A (width P) basis *
      readResidueVector φ (residueWordVector (modulus P) (width P) W) (width P) basis =
      φ (termValue a e) := by
  have coordinates := (read_vector_agreement (quotientProduct P C A W) (scaledUnit P a) (width P) e).mp h
  have products : readResidueVector φ (quotientProduct P C A W) (width P) basis =
      readResidueVector φ (scaledUnit P a) (width P) basis := by
    unfold readResidueVector
    simp_rw [coordinates]
  rw [product_vector_reads_mul φ _ _ _ _ hq basis hTable, read_scaled_unit φ a hq basis hUnit] at products
  exact products

/-- Completeness for an assigned candidate uses independence of the
basis over the finite scalar ring. Both computed coordinate vectors
are already reduced to the canonical interval. -/
theorem quotient_witness_complete {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C A a W : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (independent : Function.Injective
      (fun u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e) =>
        ∑ l, φ (u l) * basis l))
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (h : readResidueVector φ A (width P) basis *
      readResidueVector φ (residueWordVector (modulus P) (width P) W) (width P) basis =
      φ (termValue a e)) :
    termValue (quotientWitnessBit P C A a W) e = 1 := by
  let L := quotientProduct P C A W
  let R := scaledUnit P a
  have products : readResidueVector φ L (width P) basis = readResidueVector φ R (width P) basis := by
    rw [show L = quotientProduct P C A W from rfl, show R = scaledUnit P a from rfl,
      product_vector_reads_mul φ _ _ _ _ hq basis hTable, read_scaled_unit φ a hq basis hUnit]
    exact h
  let q := termValue (modulus P) e
  let left (l : Fin (termValue (width P) e)) : ZMod q := termValue (entry L (num l.val)) e
  let right (l : Fin (termValue (width P) e)) : ZMod q := termValue (entry R (num l.val)) e
  have residues : left = right := independent products
  apply (read_vector_agreement L R (width P) e).mpr
  intro l
  have hL : termValue (entry L (num l.val)) e < q := by
    dsimp only [L]
    rw [eval_eq_single e ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using l.isLt))
      (product_vector_at (modulus P) (productTable P C) (width P) A
        (residueWordVector (modulus P) (width P) W) (num l.val) Prf.hyp0),
      eval_product_coordinate _ _ _ _ _ _ e hq]
    exact Nat.mod_lt _ hq
  have hR : termValue (entry R (num l.val)) e < q := by
    rw [show R = scaledUnit P a from rfl, read_scaled_unit_at P a e hq]
    exact Nat.mod_lt _ hq
  have hVal := congrArg ZMod.val (congrFun residues l)
  simpa only [left, right, ZMod.val_cast_of_lt hL, ZMod.val_cast_of_lt hR] using hVal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthQuotientWitness
