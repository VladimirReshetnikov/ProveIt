import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueUnitSearch
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthQuotientSearch

/-!
# Read the computed unit in the realized residue algebra

Independence of the given residue basis makes the coordinate test
complete. A passing word acts as the identity on that basis and
therefore on the actual ring unit.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_eq_single eval_pw holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra (readResidueVector product_vector_at product_vector_reads_mul)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthQuotientWitness (read_vector_agreement)
open HeckeColengthQuotientSearch (exists_quotient_word read_quotient_bound)
open HeckeColengthResidueUnitSearch (coordinateVector unitProduct unitCheck unitBit residueUnitWord
  read_coordinate_vector read_unit_bit read_residue_unit_word_of_witness)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open TerminalJetResidueProducts (eval_product_coordinate)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 420000

variable {k : ℕ}

private theorem read_basis_vector {K : Type*} [CommRing K] {q D : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue q e) →+* K) (basis : Fin (termValue D e) → K) (i : Fin (termValue D e)) :
    readResidueVector φ (coordinateVector D (num i.val)) D basis = basis i := by
  unfold readResidueVector
  calc
    _ = ∑ l : Fin (termValue D e), if l = i then basis i else 0 := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [read_coordinate_vector D e i l]
      split_ifs with h
      · subst l
        simp
      · simp
    _ = _ := by simp

/-- The literal elementary-vector test checks multiplication by the
candidate word on the corresponding realized basis element. -/
theorem read_unit_check_iff_mul {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C W : PTm k)
    (hq : 1 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (independent : Function.Injective
      (fun u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e) =>
        ∑ l, φ (u l) * basis l))
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (i : Fin (termValue (width P) e)) :
    termValue (unitCheck P C W (num i.val)) e = 1 ↔
      readResidueVector φ (residueWordVector (modulus P) (width P) W) (width P) basis * basis i = basis i := by
  let L := unitProduct P C W (num i.val)
  let R := coordinateVector (width P) (num i.val)
  have readL : readResidueVector φ L (width P) basis =
      readResidueVector φ (residueWordVector (modulus P) (width P) W) (width P) basis * basis i := by
    rw [show L = unitProduct P C W (num i.val) from rfl, unitProduct,
      product_vector_reads_mul φ _ _ _ _ (by omega) basis hTable, read_basis_vector φ basis i]
  have readR : readResidueVector φ R (width P) basis = basis i := read_basis_vector φ basis i
  change termValue (unitCheck P C W (num i.val)) e = 1 ↔ _
  rw [← readL, ← readR]
  change termValue (HeckeColengthQuotientWitness.vectorAgreementBit L R (width P)) e = 1 ↔ _
  rw [read_vector_agreement L R (width P) e]
  constructor
  · intro h
    unfold readResidueVector
    simp_rw [h]
  · intro h l
    let q := termValue (modulus P) e
    let left (j : Fin (termValue (width P) e)) : ZMod q := termValue (entry L (num j.val)) e
    let right (j : Fin (termValue (width P) e)) : ZMod q := termValue (entry R (num j.val)) e
    have coefficients : left = right := independent h
    have hL : termValue (entry L (num l.val)) e < q := by
      dsimp only [L, unitProduct]
      have hl := (holds_lt (num l.val) (width P) e).2 (by simpa only [eval_numeral] using l.isLt)
      rw [eval_eq_single e hl (product_vector_at (modulus P) (productTable P C) (width P)
        (residueWordVector (modulus P) (width P) W) R (num l.val) Prf.hyp0),
        eval_product_coordinate _ _ _ _ _ _ e (by omega)]
      exact Nat.mod_lt _ (by omega)
    have hR : termValue (entry R (num l.val)) e < q := by
      change termValue (entry (coordinateVector (width P) (num i.val)) (num l.val)) e < q
      rw [read_coordinate_vector (width P) e i l]
      split_ifs <;> omega
    have values := congrArg ZMod.val (congrFun coefficients l)
    simpa only [left, right, ZMod.val_cast_of_lt hL, ZMod.val_cast_of_lt hR] using values

/-- The search needs only the actual multiplication tensor. The
existence of coordinates for the realized ring unit proves success,
and the returned word reads as that exact unit. -/
theorem residue_unit_word_reads_one {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C : PTm k)
    (hq : 1 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (independent : Function.Injective
      (fun u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e) =>
        ∑ l, φ (u l) * basis l))
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (spansOne : ∃ u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e),
      ∑ l, φ (u l) * basis l = 1) :
    termValue (residueUnitWord P C) e < (termValue (modulus P) e)^termValue (width P) e ∧
      readResidueVector φ (residueWordVector (modulus P) (width P) (residueUnitWord P C)) (width P) basis = 1 := by
  obtain ⟨u, hu⟩ := spansOne
  obtain ⟨W, hW, digits⟩ := exists_quotient_word P e hq u
  have readW : readResidueVector φ (residueWordVector (modulus P) (width P) (num W)) (width P) basis = 1 := by
    unfold readResidueVector
    simp_rw [digits]
    exact hu
  have passW : termValue (unitBit P C (num W)) e = 1 := by
    apply (read_unit_bit P C (num W) e).2
    intro i
    apply (read_unit_check_iff_mul φ C (num W) hq basis independent hTable i).2
    rw [readW, _root_.one_mul]
  have bounded : termValue (num W : PTm k) e < termValue (pw (modulus P) (width P)) e := by
    rw [eval_numeral, eval_pw]
    simpa only [read_quotient_bound] using hW
  obtain ⟨bound, passes⟩ := read_residue_unit_word_of_witness P C (num W) e bounded passW
  rw [eval_pw] at bound
  refine ⟨bound, ?_⟩
  let z := readResidueVector φ (residueWordVector (modulus P) (width P) (residueUnitWord P C)) (width P) basis
  have action (i : Fin (termValue (width P) e)) : z * basis i = basis i :=
    (read_unit_check_iff_mul φ C (residueUnitWord P C) hq basis independent hTable i).1
      ((read_unit_bit P C (residueUnitWord P C) e).1 passes i)
  change z = 1
  calc
    z = z * 1 := (_root_.mul_one _).symm
    _ = z * (∑ l, φ (u l) * basis l) := congrArg (z * ·) hu.symm
    _ = ∑ l, φ (u l) * basis l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_left_comm, action]
    _ = 1 := hu

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitReading
