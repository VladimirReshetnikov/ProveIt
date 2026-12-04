import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct

/-! The literal rectangular product reads as ordinary multiplication in the same quotient ring. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularQuotientReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms_sound)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardArithmetic (holds_lt eval_rem eval_sumF eval_inst2)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthCarryCoefficientSupport (carryDotTerm)
open HeckeColengthCarryCoefficientSum (carryDotSum dot_body_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (readResidueVector productVector product_vector_reads_mul)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect residue_matrix_product_rect_at)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

set_option autoImplicit false
set_option maxHeartbeats 510000

open scoped BigOperators

variable {k : ℕ} {e : Fin k → ℕ} {K : Type*} [CommRing K] {q : PTm k}

/-- Read a rectangular matrix in the same basis as its scalar and
tensor words. Both array indices retain their source positions. -/
def readRectangularResidueMatrix (φ : ZMod (termValue q e) →+* K) (A n r d : PTm k)
    (basis : Fin (termValue d e) → K) : Matrix (Fin (termValue n e)) (Fin (termValue r e)) K :=
  fun i j => readResidueVector φ (cell A (num i.val) (num j.val)) d basis

/-- The literal dot products act by ordinary matrix multiplication
after interpreting the actual multiplication tensor of the quotient. -/
theorem read_rectangular_residue_product {P : PTm k} (φ : ZMod (termValue (modulus P) e) →+* K)
    (C M A n r : PTm k) (hq : 0 < termValue (modulus P) e)
    (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l) :
    readRectangularResidueMatrix φ (residueMatrixProductRect P C M A n r) n r (width P) basis =
      readRectangularResidueMatrix φ M n n (width P) basis *
        readRectangularResidueMatrix φ A n r (width P) basis := by
  classical
  ext i j
  let B := residueMatrixProductRect P C M A n r
  let i' : PTm k := num i.val
  let j' : PTm k := num j.val
  let term (s : ℕ) := productVector (modulus P) (productTable P C) (width P) (cell M i' (num s)) (cell A (num s) j')
  have hi := (holds_lt i' n e).2 (by simpa only [i', eval_numeral] using i.isLt)
  have hj := (holds_lt j' r e).2 (by simpa only [j', eval_numeral] using j.isLt)
  have coordinate (l : Fin (termValue (width P) e)) :
      termValue (entry (cell B i' j') (num l.val)) e =
        termValue (rem (carryDotSum P C M A n i' j' (num l.val)) (modulus P)) e := by
    let Δ := [lt (num l.val) (width P), lt j' r, lt i' n]
    have proof := residue_matrix_product_rect_at (Γ := Δ) P C M A n r i' j' (num l.val)
      Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
    have hl := (holds_lt (num l.val) (width P) e).2 (by simpa only [eval_numeral] using l.isLt)
    exact naturalTerms_sound proof e (by simp [Δ, hi, hj, hl])
  change readResidueVector φ (cell B i' j') (width P) basis = _
  calc
    _ = ∑ s ∈ Finset.range (termValue n e), readResidueVector φ (term s) (width P) basis := by
      unfold readResidueVector
      simp_rw [coordinate, eval_rem _ _ e hq, ZMod.natCast_mod, carryDotSum, eval_sumF, Nat.cast_sum,
        map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      conv_lhs => rw [← eval_numeral s e, ← eval_inst2,
        StandardArithmetic.eval_eq e (dot_body_at P C M A i' j' (num s) (num l.val))]
      rfl
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [Matrix.mul_apply, readRectangularResidueMatrix, term]
      exact Finset.sum_congr rfl fun s _ ↦ product_vector_reads_mul φ _ _ _ _ hq basis hTable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularQuotientReading
