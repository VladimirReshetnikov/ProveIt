import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthPackedSmithInput
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularCertificateReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicTensorReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardEuclideanReading

/-! Read the original packed Smith projection and its computed carrier in one monic quotient. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrescribedCarrierReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (holds_lt holds_le eval_eq eval_pw eval_two eval_zero)
open StandardEuclideanReading (eval_eqb)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicTensorReading (residueMonicPolynomial monic_product_table_reads_powers)
open HeckeColengthMonicUnitDigits (monic_raw_unit_digit_at)
open HeckeColengthMonicWordLift (prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPackedSmithInput (packedSmithInput read_packed_smith_input)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthRawWordEdge (readRawRow)
open HeckeColengthRectangularCertificateReading (read_rectangular_coefficient_certificate)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix)
open HeckeColengthRectangularQuotientReading (readRectangularResidueMatrix)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open TerminalFiniteAlgebraEmbedding (basisProductEntry subst_basisProductEntry)

set_option autoImplicit false
set_option maxHeartbeats 630000

open scoped BigOperators

variable {k : ℕ} {Γ : List (Fm PTm k)} {e : Fin k → ℕ} {R : Type*} [CommRing R]

/-- The exact packed projection and computed carrier give the
quotient certificate in the powers of the prescribed monic root. -/
theorem read_prescribed_packed_smith_carrier (p D S W E n r H : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hn : Γ ⊢[PRAAx] le one n) (budget : Γ ⊢[PRAAx] le (columnExponentSum E r) H)
    (hΓ : ∀ f ∈ Γ, naturalTerms.Holds f e) :
    let q := pw p (succ H)
    let F := prescribedMonicWord p (succ H) D
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let A := packedSmithInput P W n r
    let B := rectangularCoefficientPrefix P C A p E n r r
    let d := width P
    ∀ (φ : ZMod (termValue (modulus P) e) →+* R) (z : R),
      Polynomial.eval₂ φ z
        (residueMonicPolynomial (termValue (modulus P) e) (termValue d e) (termValue F e)) = 0 →
      let basis := fun l : Fin (termValue d e) => z^l.val
      let U := readRectangularResidueMatrix φ B n n d basis
      let Y : Matrix (Fin (termValue n e)) (Fin (termValue r e)) R :=
        fun i j => readRawRow φ W (num j.val + r*num i.val) basis
      (U.det = (termValue p e : R) ^ termValue (columnExponentSum E r) e) ∧
      U.det ∣ (termValue p e : R)^termValue H e ∧
      ∀ i j, (termValue p e : R)^termValue (entry E (num j.val)) e ∣ (U * Y) i j := by
  intro q F C P A B d φ z root basis U Y
  classical
  let Q := modulus P
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hp : Γ ⊢[PRAAx] le two p := (prime_of_test hpc).andE₁
  have q₂ : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have fit := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two q₂)
  have qNat : 1 < termValue Q e :=
    (holds_le two Q e).1 (naturalTerms_sound (le_congr (.eqRefl two) fields.andE₁.eqSymm q₂) e hΓ)
  have dNat : 0 < termValue d e :=
    (holds_le one d e).1 (naturalTerms_sound (le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD) e hΓ)
  have bound : termValue F e < (termValue Q e)^termValue d e := by
    have proof := lt_congr (.eqRefl F)
      (congrAp2 powF fields.andE₂.andE₁ fields.andE₁).eqSymm fit
    simpa only [eval_pw] using (holds_lt _ _ e).1 (naturalTerms_sound proof e hΓ)
  let C' := monicProductWord Q d F
  have sameTensor : Γ ⊢[PRAAx] C' ≐ C := by
    ipra_congr (monicProductWord (var 0) (var 1) (var 2) : PTm 3)
      with [fields.andE₁, fields.andE₂.andE₁, .eqRefl F]
  have table (i j : Fin (termValue d e)) : basis i * basis j = ∑ l : Fin (termValue d e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l := by
    refine (monic_product_table_reads_powers φ F z qNat bound root i j).trans ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    have coef : Γ ⊢[PRAAx]
        basisProductEntry (productTable P C') (num i.val) (num j.val) (num l.val) ≐
        basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val) := by
      ipra_congr (basisProductEntry (productTable (var 0) (var 1)) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl P, sameTensor, .eqRefl _, .eqRefl _, .eqRefl _]
    rw [show termValue (basisProductEntry (productTable P C') (num i.val) (num j.val) (num l.val)) e = _
      from naturalTerms_sound coef e hΓ]
    rfl
  have unitDigit (l : Fin (termValue d e)) : termValue (entry (unitVector P) (num l.val)) e =
      if l.val = 0 then 1 else 0 := by
    let Δ := lt (num l.val) d :: Γ
    have hl := (holds_lt (num l.val) d e).2 (by simpa only [eval_numeral] using l.isLt)
    have prf := monic_raw_unit_digit_at (Γ := Δ) q D F S (num l.val) q₂.wk hD.wk fit.wk Prf.hyp0
    have same : termValue (entry (unitVector P) (num l.val)) e = termValue (eqb (num l.val) zero) e :=
      naturalTerms_sound prf e (by
        intro a ha
        rcases List.mem_cons.mp ha with h | h
        · exact h.symm ▸ hl
        · exact hΓ _ h)
    rw [same, eval_eqb, eval_numeral, eval_zero]
  have unit : readResidueVector φ (unitVector P) d basis = 1 := by
    unfold readResidueVector
    simp_rw [unitDigit]
    let i0 : Fin (termValue d e) := ⟨0, dNat⟩
    rw [Finset.sum_eq_single i0]
    · simp [i0, basis]
    · intro l _ hne
      have h : l.val ≠ 0 := fun eq => hne (Fin.ext eq)
      simp [h]
    · simp
  have certify := read_rectangular_coefficient_certificate p D S A E n r H hpc hD found hn budget hΓ
    φ basis (Nat.zero_lt_of_lt qNat) table unit
  have sourceRead : readRectangularResidueMatrix φ A n r d basis = Y :=
    read_packed_smith_input φ W n r (Nat.zero_lt_of_lt qNat) basis
  exact ⟨certify.1, certify.2.1, sourceRead ▸ certify.2.2⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPrescribedCarrierReading
