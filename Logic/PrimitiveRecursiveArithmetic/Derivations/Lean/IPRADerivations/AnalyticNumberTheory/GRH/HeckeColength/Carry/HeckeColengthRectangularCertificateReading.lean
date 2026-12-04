import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularQuotientReading

/-! Interpret the actual rectangular carrying witness in the same finite quotient. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularCertificateReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (holds_lt holds_le eval_rem eval_mul eval_pw eval_zero eval_two)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum determinantDigit)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRectangularCertificate (monic_rectangular_coefficient_certificate_at)
open HeckeColengthRectangularDeterminant (monic_rectangular_prefix_det_at)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix)
open HeckeColengthRectangularQuotientReading (readRectangularResidueMatrix read_rectangular_residue_product)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthResidueDeterminant (residueDeterminant residue_determinant_reads_det)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

set_option autoImplicit false
set_option maxHeartbeats 590000

open scoped BigOperators

variable {k : ℕ} {Γ : List (Fm PTm k)} {e : Fin k → ℕ} {R : Type*} [CommRing R]

private theorem read_residue_vector_dvd {q : PTm k} (φ : ZMod (termValue q e) →+* R)
    (A D : PTm k) (basis : Fin (termValue D e) → R) (b : ℕ)
    (h : ∀ l : Fin (termValue D e), termValue (entry A (num l.val)) e % b = 0) :
    (b : R) ∣ readResidueVector φ A D basis := by
  choose v hv using fun l => Nat.dvd_of_mod_eq_zero (h l)
  refine ⟨∑ l, φ (v l : ZMod (termValue q e)) * basis l, ?_⟩
  unfold readResidueVector
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hv l, Nat.cast_mul, map_mul, map_natCast, _root_.mul_assoc]

/-- The matrix read from the literal coefficient program supplies
the two exact quotient checks of the original Smith carrying witness. -/
theorem read_rectangular_coefficient_certificate (p D S A E n r H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hn : Γ ⊢[PRAAx] le one n) (budget : Γ ⊢[PRAAx] le (columnExponentSum E r) H)
    (hΓ : ∀ a ∈ Γ, naturalTerms.Holds a e) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let B := rectangularCoefficientPrefix P C A p E n r r
    let d := width P
    ∀ (φ : ZMod (termValue (modulus P) e) →+* R) (basis : Fin (termValue d e) → R),
      0 < termValue (modulus P) e →
      (∀ i j, basis i * basis j = ∑ l : Fin (termValue d e),
        φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l) →
      readResidueVector φ (unitVector P) d basis = 1 →
      let U := readRectangularResidueMatrix φ B n n d basis
      let Y := readRectangularResidueMatrix φ A n r d basis
      (U.det = (termValue p e : R) ^ termValue (columnExponentSum E r) e) ∧
      U.det ∣ (termValue p e : R) ^ termValue H e ∧
      ∀ i j, (termValue p e : R) ^ termValue (entry E (num j.val)) e ∣ (U * Y) i j := by
  intro q C P B d φ basis hq table unit U Y
  let Q := modulus P
  let T := productTable P C
  let u := unitVector P
  let a := pw p (columnExponentSum E r)
  let det := residueDeterminant Q T d u B n
  have dimension (l : Fin (termValue d e)) : naturalTerms.Holds (lt (num l.val) d) e :=
    (holds_lt _ _ e).2 (by simpa only [eval_numeral] using l.isLt)
  have detDigit (l : Fin (termValue d e)) :
      termValue (entry det (num l.val)) e =
        termValue (rem (a * entry u (num l.val)) Q) e := by
    let Δ := lt (num l.val) d :: Γ
    have prf := monic_rectangular_prefix_det_at (Γ := Δ) p D S A E n r H r (num l.val)
      hpc.wk hD.wk found.wk hn.wk (le_refl r) Prf.hyp0
    exact naturalTerms_sound prf e (by
      intro A' hA'
      rcases List.mem_cons.mp hA' with hA' | hA'
      · exact hA'.symm ▸ dimension l
      · exact hΓ _ hA')
  have detRead : readResidueVector φ det d basis = U.det :=
    residue_determinant_reads_det φ T d u B n hq basis table unit
  have detValue : U.det = (termValue p e : R) ^ termValue (columnExponentSum E r) e := by
    rw [← detRead]
    unfold readResidueVector
    calc
      _ = ∑ l : Fin (termValue d e),
          (termValue a e : R) * ((termValue (entry u (num l.val)) e : R) * basis l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [detDigit l, eval_rem _ _ e hq, ZMod.natCast_mod, map_natCast, eval_mul, Nat.cast_mul, _root_.mul_assoc]
      _ = _ := by
        rw [← Finset.mul_sum, show (∑ l : Fin (termValue d e),
          (termValue (entry u (num l.val)) e : R) * basis l) = 1 by
          simpa only [readResidueVector, map_natCast] using unit, mul_one, show termValue a e = _ from eval_pw _ _ _, Nat.cast_pow]
  have budgetVal := (holds_le _ _ e).1 (naturalTerms_sound budget e hΓ)
  refine ⟨detValue, detValue ▸ pow_dvd_pow _ budgetVal, ?_⟩
  let after := residueMatrixProductRect P C B A n r
  have action : readRectangularResidueMatrix φ after n r d basis = U * Y :=
    read_rectangular_residue_product φ C B A n r hq basis table
  have primePos : 0 < termValue p e := by
    have h := (holds_le two p e).1 (naturalTerms_sound (prime_of_test hpc).andE₁ e hΓ)
    exact Nat.lt_of_lt_of_le (by decide : 0 < 2) (by simpa only [eval_two] using h)
  intro i j
  rw [← action]
  let i' : PTm k := num i.val
  let j' : PTm k := num j.val
  let b := pw p (entry E j')
  have inRow : naturalTerms.Holds (lt i' n) e := (holds_lt _ _ e).2 (by simpa only [i', eval_numeral] using i.isLt)
  have inCol : naturalTerms.Holds (lt j' r) e := (holds_lt _ _ e).2 (by simpa only [j', eval_numeral] using j.isLt)
  have remZero (l : Fin (termValue d e)) :
      termValue (entry (cell after i' j') (num l.val)) e % termValue b e = 0 := by
    let Δ := lt (num l.val) d :: lt j' r :: lt i' n :: Γ
    have prf := (monic_rectangular_coefficient_certificate_at (Γ := Δ) p D S A E n r H i' j' (num l.val)
      hpc.wk.wk.wk hD.wk.wk.wk found.wk.wk.wk budget.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0).andE₂
    have result : termValue (rem (entry (cell after i' j') (num l.val)) b) e = termValue zero e :=
      naturalTerms_sound prf e (by simpa [Δ, dimension l, inCol, inRow] using hΓ)
    have bPos : 0 < termValue b e := by
      change 0 < termValue (pw p (entry E j')) e
      rw [eval_pw]
      exact pow_pos primePos _
    rwa [eval_rem _ _ e bPos, eval_zero] at result
  have divides := read_residue_vector_dvd φ (cell after i' j') d basis (termValue b e) remZero
  simpa only [readRectangularResidueMatrix, i', j', b, eval_pw, Nat.cast_pow] using divides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularCertificateReading
