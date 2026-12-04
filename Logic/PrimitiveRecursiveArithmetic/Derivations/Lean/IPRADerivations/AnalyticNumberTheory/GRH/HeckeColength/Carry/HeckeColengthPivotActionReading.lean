import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotMatrixReading

/-!
# The carrying matrix clears the same source coordinates
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotActionReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq product_vector_reads_mul)
open HeckeColengthResidueDeterminant (residueMatrix)
open HeckeColengthQuotientSearch (quotientBound)
open HeckeColengthQuotientWitness (quotientProduct)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthPivotQuotient (findQuotient quotient_coordinate_at)
open HeckeColengthPivotMatrix (unitVector rowQuotient pivotMatrix)
open HeckeColengthPivotMatrixReading (read_pivot_matrix)
open StandardArithmetic (holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (eval_entry)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ}

/-- The selected object quotient satisfies the exact multiplication
relation in the residue algebra that realizes the packet. -/
theorem read_quotient_equation {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C X Y : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hs : termValue (findQuotient P C X Y) e < termValue (quotientBound P) e) :
    readResidueVector φ X (width P) basis *
      readResidueVector φ (residueWordVector (modulus P) (width P) (findQuotient P C X Y)) (width P) basis =
      readResidueVector φ Y (width P) basis := by
  rw [← product_vector_reads_mul φ _ _ _ _ hq basis hTable]
  unfold readResidueVector
  apply Finset.sum_congr rfl
  intro l _
  let W := findQuotient P C X Y
  let Δ := [lt (num l.val : PTm k) (width P), lt W (quotientBound P)]
  have hl := (holds_lt (num l.val) (width P) e).2 (by simpa only [eval_numeral] using l.isLt)
  have hSearch := (holds_lt W (quotientBound P) e).2 hs
  have eq : termValue (entry (quotientProduct P C X W) (num l.val)) e = termValue (entry Y (num l.val)) e :=
    naturalTerms_sound (quotient_coordinate_at (Γ := Δ) P C X Y (num l.val) Prf.hyp0.wk Prf.hyp0) e
      (by simp [Δ, hl, hSearch])
  rw [eq]

/-- Multiplying by the actual computed carrying matrix gives the
coefficient cleared by the selected quotient in every nonpivot row.
At the pivot it gives the prescribed scalar times the same coefficient. -/
theorem read_pivot_action {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C F a p n : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (unitVector P) (width P) basis = 1)
    (hp : termValue p e < termValue n e)
    (hs : ∀ i : Fin (termValue n e), i.val ≠ termValue p e →
      termValue (rowQuotient P C F p (num i.val)) e < termValue (quotientBound P) e)
    (i : Fin (termValue n e)) :
    (residueMatrix φ (pivotMatrix P C F a p n) n (width P) basis).mulVec
      (fun j ↦ readResidueVector φ (entry F (num j.val)) (width P) basis) i =
      if i.val = termValue p e then φ (termValue a e) * readResidueVector φ (entry F p) (width P) basis
      else 0 := by
  let j₀ : Fin (termValue n e) := ⟨termValue p e, hp⟩
  let f (j : Fin (termValue n e)) := readResidueVector φ (entry F (num j.val)) (width P) basis
  let u (j : Fin (termValue n e)) := readResidueVector φ
    (residueWordVector (modulus P) (width P) (rowQuotient P C F p (num j.val))) (width P) basis
  have hF : f j₀ = readResidueVector φ (entry F p) (width P) basis := by
    apply read_residue_vector_of_value_eq φ _ basis
    simp only [eval_entry, eval_numeral, j₀]
  rw [read_pivot_matrix φ C F a p n hq basis hUnit hp]
  change (∑ j, ((1 : Matrix (Fin (termValue n e)) (Fin (termValue n e)) K).updateCol j₀
      (fun j ↦ if j.val = termValue p e then φ (termValue a e) else -u j)) i j * f j) =
    if i.val = termValue p e then φ (termValue a e) * readResidueVector φ (entry F p) (width P) basis else 0
  by_cases hi : i = j₀
  · subst i
    rw [Fintype.sum_eq_single j₀]
    · simp only [Matrix.updateCol_self, j₀, if_true]
      rw [show f ⟨termValue p e, hp⟩ = _ from hF]
    · intro j hj
      simp only [Matrix.updateCol_ne hj, Matrix.one_apply, if_neg (Ne.symm hj), MulZeroClass.zero_mul]
  · have hva : i.val ≠ termValue p e := mt (fun h ↦ Fin.ext h : _ → i = j₀) hi
    have hCancel : readResidueVector φ (entry F p) (width P) basis * u i = f i :=
      read_quotient_equation φ C (entry F p) (entry F (num i.val)) hq basis hTable (hs i hva)
    rw [if_neg hva, Fintype.sum_eq_add i j₀ hi]
    · simp only [Matrix.updateCol_ne hi, Matrix.one_apply, if_true, MulOneClass.one_mul,
        Matrix.updateCol_self, if_neg hva, neg_mul]
      rw [_root_.mul_comm (u i) (f j₀), hF, hCancel, add_neg_cancel]
    · intro j hj
      simp only [Matrix.updateCol_ne hj.2, Matrix.one_apply, if_neg (Ne.symm hj.1), MulZeroClass.zero_mul]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotActionReading
