import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeCongruence
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicConvolutionNorm
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPlaceIntegralCertificate

/-!
# A modular inverse for the actual monic multiplication norm

The inverse certificate compares the entries of the multiplication
matrix of the computed product remainder with the identity modulo the
prime. A passing certificate makes the actual determinant a prime unit,
without an exact inverse over the rationals or a local valuation table.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMonicResidueUnit

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup delta)
open GaussianScalarIdentityDeterminant (identityEntries identity_det_of_entries)
open RationalGaussianEmbedding (scalarOne scalarZero embed embed_congr embed_eq_iff embed_zero embed_one)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalPrimeValuation (nonzero value)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder)
open RationalDeterminantPrimeIntegral (integralMatrix integral_multiply determinant_integral)
open RationalDeterminantPrimeCongruence (sameResidue determinant_residue matrixResidueBit matrix_residue_bit_sound)
open RationalMonicPlaceIntegralCertificate (denominatorBit denominator_bit_sound)
open RationalPrimeCongruence (of_rationalEq numerator_unit_of_congruent one_numerator_unit
  left_numerator_unit_of_product unit_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def identityEntry (i j : PTm n) : PTm n :=
  RationalArithmetic.select (eqb i j) scalarZero scalarOne

private def identityBody : PTm 3 := identityEntry (var 0) (var 1)

def scalarIdentity (m : PTm n) : PTm n := table identityBody m m zero
ipra_subst identityEntry [RationalArithmetic.select, RationalGaussianEmbedding.subst_scalarZero,
  RationalGaussianEmbedding.subst_scalarOne]
ipra_subst scalarIdentity

private theorem identity_entry_embed (i j : PTm n) :
    Γ ⊢[PRAAx] embed (identityEntry i j) ≐ delta i j := by
  refine .orE (Foundations.BoundedReflection.eqb_cases i j) ?_ ?_
  · have a := RationalArithmetic.select_zero _ scalarZero scalarOne (Prf.hyp0 : (eqb i j ≐ zero) :: Γ ⊢[PRAAx] _)
    have b := RationalArithmetic.select_zero _ GaussianRationalHorner.qzero
      GaussianRationalSyntheticDivision.qone (Prf.hyp0 : (eqb i j ≐ zero) :: Γ ⊢[PRAAx] _)
    exact (embed_congr a).eqTrans (embed_zero.eqTrans b.eqSymm)
  · have a := RationalArithmetic.select_one _ scalarZero scalarOne (Prf.hyp0 : (eqb i j ≐ one) :: Γ ⊢[PRAAx] _)
    have b := RationalArithmetic.select_one _ GaussianRationalHorner.qzero
      GaussianRationalSyntheticDivision.qone (Prf.hyp0 : (eqb i j ≐ one) :: Γ ⊢[PRAAx] _)
    exact (embed_congr a).eqTrans (embed_one.eqTrans b.eqSymm)

private theorem identity_cell (m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (scalarIdentity m) i j ≐ identityEntry i j := by
  simpa only [scalarIdentity,identityBody,inst3,subst_identityEntry,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one] using table_lookup identityBody m m zero i j hi hj

theorem identity_determinant (m : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (determinant (scalarIdentity m) m) scalarOne := by
  let I := RationalRowSpanGaussianEmbedding.matrix (scalarIdentity m) m m
  have h : Γ ⊢[PRAAx] identityEntries I m := by
    refine .allI (.impI (.allI (.impI ?_)))
    let m₂ := Syn.shift (Syn.shift m)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let E := lt (var 0) m₂ :: Δ.map Fm.shift
    have ltI : Δ ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
    have hi : E ⊢[PRAAx] lt (var 1) m₂ := by
      simpa only [E,m₂,Syn.shift,subst_lt,Syn.subst_var,Fin.succ_zero_eq_one] using (Order.shift_lt ltI).wk
    have hj : E ⊢[PRAAx] lt (var 0) m₂ := Prf.hyp0
    have e := (RationalRowSpanGaussianEmbedding.matrix_lookup (scalarIdentity m₂) m₂ m₂
      (var 1) (var 0) hi hj).eqTrans
      ((embed_congr (identity_cell m₂ (var 1) (var 0) hi hj)).eqTrans (identity_entry_embed (var 1) (var 0)))
    simpa only [I,m₂,E,Δ,Syn.shift,subst_scalarIdentity,subst_cell,GaussianRationalFiberVandermonde.subst_delta,
      RationalRowSpanGaussianEmbedding.subst_matrix,Fin.succ_zero_eq_one,Syn.subst_var] using e
  exact (embed_eq_iff _ _).iffMp ((determinant_embedding (scalarIdentity m) m).eqTrans
    ((identity_det_of_entries _ m h).eqTrans embed_one.eqSymm))

/-- Compare the actual product-remainder multiplication table to the
literal identity table, entry by entry in prime-integral rational arithmetic. -/
def inverseResidue (p F G H m : PTm n) : Fm PTm n :=
  RationalDeterminantPrimeCongruence.matrix p (multiplicationMatrix F (productRemainder F G H m) m)
    (scalarIdentity m) m

theorem norm_unit_of_modular_inverse (p F G H m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hLen : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (hH : Γ ⊢[PRAAx] rowShape H m zero)
    (iG : Γ ⊢[PRAAx] integralMatrix p (multiplicationMatrix F G m) m)
    (iH : Γ ⊢[PRAAx] integralMatrix p (multiplicationMatrix F H m) m)
    (h : Γ ⊢[PRAAx] inverseResidue p F G H m) :
    Γ ⊢[PRAAx] nonzero (norm F G m) ⋏ ZT.eq (value p (norm F G m)) (ZT.ofNat zero) := by
  let I := determinant (scalarIdentity m) m
  let R := norm F (productRemainder F G H m) m
  let A := norm F G m
  let B := norm F H m
  let P := RationalArithmetic.multiply A B
  have hR : Γ ⊢[PRAAx] sameResidue p R I := determinant_residue p _ _ m hp h
  have nI := numerator_unit_of_congruent p I scalarOne hp hR.andE₂.andE₁
    (of_rationalEq p I scalarOne hp (identity_determinant m)) (one_numerator_unit p hp)
  have nR := numerator_unit_of_congruent p R I hp hR.andE₁ hR.andE₂.andE₂ nI
  have a := determinant_integral p (multiplicationMatrix F G m) m hp iG
  have b := determinant_integral p (multiplicationMatrix F H m) m hp iH
  have pI := integral_multiply p A B hp a b
  have e := RationalMonicConvolutionNorm.norm_multiply_remainder F G H m hm hLen hF hG hH
  have pN := numerator_unit_of_congruent p P R hp pI
    (of_rationalEq p P R hp (Prf.eqSymm e)) nR
  exact unit_value p A hp a (left_numerator_unit_of_product p A B hp a b pN)

/-- The certificate reads the denominators of the two actual
multiplication tables and the residues of the computed product table. -/
def modularInverseCertificate (p F G H m : PTm n) : Fm PTm n :=
  (denominatorBit p (multiplicationMatrix F G m) m ≐ one) ⋏
    (denominatorBit p (multiplicationMatrix F H m) m ≐ one) ⋏
      (matrixResidueBit p (multiplicationMatrix F (productRemainder F G H m) m) (scalarIdentity m) m ≐ one)

theorem modular_inverse_certificate_sound (p F G H m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hLen : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hG : Γ ⊢[PRAAx] rowShape G m zero) (hH : Γ ⊢[PRAAx] rowShape H m zero)
    (h : Γ ⊢[PRAAx] modularInverseCertificate p F G H m) :
    Γ ⊢[PRAAx] nonzero (norm F G m) ⋏ ZT.eq (value p (norm F G m)) (ZT.ofNat zero) :=
  norm_unit_of_modular_inverse p F G H m hp hm hLen hF hG hH
    (denominator_bit_sound _ _ _ h.andE₁) (denominator_bit_sound _ _ _ h.andE₂.andE₁)
    (matrix_residue_bit_sound _ _ _ _ h.andE₂.andE₂)

theorem modular_inverse_certificate_sound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (prime (var 0) ⟶ le one (var 4) ⟶ length (var 1) ≐ var 4 ⟶
      rowShape (var 1) (var 4) zero ⟶ rowShape (var 2) (var 4) zero ⟶ rowShape (var 3) (var 4) zero ⟶
      modularInverseCertificate (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      nonzero (norm (var 1) (var 2) (var 4)) ⋏
        ZT.eq (value (var 0) (norm (var 1) (var 2) (var 4))) (ZT.ofNat zero)) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (.impI (.impI (.impI
    (modular_inverse_certificate_sound _ _ _ _ _ Prf.hyp1.wk.wk.wk.wk.wk Prf.hyp1.wk.wk.wk.wk
      Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0))))))))

theorem norm_unit_of_modular_inverse_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (prime (var 0) ⟶ le one (var 4) ⟶ length (var 1) ≐ var 4 ⟶
      rowShape (var 1) (var 4) zero ⟶ rowShape (var 2) (var 4) zero ⟶ rowShape (var 3) (var 4) zero ⟶
      integralMatrix (var 0) (multiplicationMatrix (var 1) (var 2) (var 4)) (var 4) ⟶
      integralMatrix (var 0) (multiplicationMatrix (var 1) (var 3) (var 4)) (var 4) ⟶
      inverseResidue (var 0) (var 1) (var 2) (var 3) (var 4) ⟶
      nonzero (norm (var 1) (var 2) (var 4)) ⋏
        ZT.eq (value (var 0) (norm (var 1) (var 2) (var 4))) (ZT.ofNat zero)) :=
  closeUniv 5 (.impI (.impI (.impI (.impI (.impI (.impI (.impI (.impI (.impI
    (norm_unit_of_modular_inverse _ _ _ _ _
      Prf.hyp1.wk.wk.wk.wk.wk.wk.wk Prf.hyp1.wk.wk.wk.wk.wk.wk Prf.hyp1.wk.wk.wk.wk.wk
      Prf.hyp1.wk.wk.wk.wk Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0))))))))))

end LeanProofs.IPRA.Analysis.RationalMonicResidueUnit
