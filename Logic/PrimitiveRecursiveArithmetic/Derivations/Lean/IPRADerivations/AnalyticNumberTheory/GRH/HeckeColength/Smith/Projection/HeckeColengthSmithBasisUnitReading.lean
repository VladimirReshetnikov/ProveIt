import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Inverse.HeckeColengthSmithBackwardThrough
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularQuotientReading
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The computed backward matrix certifies the exact emitted left
basis as a unit in its realized finite residue algebra. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBasisUnitReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector zeroVector)
open HeckeColengthRectangularQuotientReading (read_rectangular_residue_product)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthResidueDeterminant (residueMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity residue_identity_cell_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSelectedDeterminant (residueWordVector read_residue_word_vector_at)
open HeckeColengthSmithBackwardBasis (smithBasisBackward)
open HeckeColengthSmithBackwardThrough (monic_smith_backward_left_inverse_at)
open HeckeColengthSmithBasisPrefix (smithEmittedBasis)
open StandardArithmetic (eval_add eval_mul eval_monus eval_rem eval_zero holds_lt)
open StandardEuclideanReading (eval_eqb)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 520000

variable {k : ℕ} {Γ : List (Fm PTm k)} {ν : Fin k → ℕ} {K : Type*} [CommRing K]

private theorem read_residue_identity (P n : PTm k) (φ : ZMod (termValue (modulus P) ν) →+* K)
    (basis : Fin (termValue (width P) ν) → K) (positive : 0 < termValue (modulus P) ν)
    (unit : readResidueVector φ (unitVector P) (width P) basis = 1) :
    residueMatrix φ (residueIdentity P n) n (width P) basis = 1 := by
  classical
  ext i j
  let I : PTm k := num i.val
  let J : PTm k := num j.val
  have row := (holds_lt I n ν).2 (by simpa only [I, eval_numeral] using i.isLt)
  have col := (holds_lt J n ν).2 (by simpa only [J, eval_numeral] using j.isLt)
  let Δ := [lt J n, lt I n]
  have read : termValue (cell (residueIdentity P n) I J) ν =
      termValue (sel (eqb I J) (unitVector P) (zeroVector P)) ν :=
    naturalTerms_sound (residue_identity_cell_at (Γ := Δ) P n I J Prf.hyp0.wk Prf.hyp0) ν
      (by simp [Δ, row, col])
  change readResidueVector φ (cell (residueIdentity P n) I J) (width P) basis = _
  rw [read_residue_vector_of_value_eq φ (width P) basis read, Matrix.one_apply]
  by_cases same : i = j
  · have sameVal : i.val = j.val := congrArg Fin.val same
    have selUnit : termValue (sel (eqb I J) (unitVector P) (zeroVector P)) ν = termValue (unitVector P) ν := by
      simp [I, J, sel, eval_eqb, eval_add, eval_mul, eval_monus, eval_numeral, sameVal]
    rw [read_residue_vector_of_value_eq φ (width P) basis selUnit, unit, if_pos same]
  · have away : i.val ≠ j.val := mt Fin.ext same
    have selZero : termValue (sel (eqb I J) (unitVector P) (zeroVector P)) ν = termValue (zeroVector P) ν := by
      simp [I, J, sel, eval_eqb, eval_add, eval_mul, eval_monus, eval_numeral, away]
    rw [read_residue_vector_of_value_eq φ (width P) basis selZero, if_neg same]
    unfold readResidueVector zeroVector
    simp only [read_residue_word_vector_at _ _ _ ν positive, eval_zero, Nat.zero_div, Nat.zero_mod,
      Nat.cast_zero, map_zero, MulZeroClass.zero_mul, Finset.sum_const_zero]

/-- Read the actual computed left inverse over the realized residue
algebra. This gives the unit determinant of the same emitted basis. -/
theorem read_smith_emitted_basis_determinant_unit (q D F S p H A n U : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (trueΓ : ∀ f ∈ Γ, naturalTerms.Holds f ν) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let G := smithEmittedBasis P C p H A n U
    ∀ (φ : ZMod (termValue Q ν) →+* K) (basis : Fin (termValue d ν) → K),
      0 < termValue Q ν →
      (∀ i j, basis i * basis j = ∑ l, φ (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) ν) * basis l) →
      readResidueVector φ (unitVector P) d basis = 1 →
      IsUnit (residueMatrix φ G n d basis).det := by
  intro C P Q d T G φ basis positive multiplication unit
  let E := smithBasisBackward P C p H A n U n
  let M := residueMatrixProductRect P C E G n n
  have prod : residueMatrix φ M n d basis = residueMatrix φ E n d basis * residueMatrix φ G n d basis :=
    read_rectangular_residue_product φ C E G n n positive basis multiplication
  apply Matrix.isUnit_det_of_left_inverse (B := residueMatrix φ E n d basis)
  rw [← prod, ← read_residue_identity P n φ basis positive unit]
  ext i j
  let I : PTm k := num i.val
  let J : PTm k := num j.val
  have row := (holds_lt I n ν).2 (by simpa only [I, eval_numeral] using i.isLt)
  have col := (holds_lt J n ν).2 (by simpa only [J, eval_numeral] using j.isLt)
  change readResidueVector φ (cell M I J) d basis = readResidueVector φ (cell (residueIdentity P n) I J) d basis
  unfold readResidueVector
  apply Finset.sum_congr rfl
  intro l _
  let Δ := lt (num l.val) d :: lt J n :: lt I n :: Γ
  have digit := (holds_lt (num l.val) d ν).2 (by simpa only [eval_numeral] using l.isLt)
  have hΔ (f : Fm PTm k) (hf : f ∈ Δ) : naturalTerms.Holds f ν := by
    rcases List.mem_cons.mp hf with rfl | hf
    · exact digit
    rcases List.mem_cons.mp hf with rfl | hf
    · exact col
    rcases List.mem_cons.mp hf with rfl | hf
    · exact row
    · exact trueΓ f hf
  have entryEq : termValue (entry (cell M I J) (num l.val)) ν =
      termValue (rem (entry (cell (residueIdentity P n) I J) (num l.val)) Q) ν :=
    naturalTerms_sound (monic_smith_backward_left_inverse_at q D F S p H A n U I J (num l.val)
      hq.wk.wk.wk hD.wk.wk.wk hF.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0) ν hΔ
  rw [entryEq, eval_rem _ _ _ positive, ZMod.natCast_mod]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithBasisUnitReading
