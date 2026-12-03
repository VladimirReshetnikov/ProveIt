import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPlaceProfile

/-!
# Entry tests for the outside factors in a local norm presentation

Compute the denominator test on the entries of each basis-change
matrix and its supplied inverse. Combine it with the bounded inverse
product test to prove valuation zero for their computed determinants.
The profile then gives the finite-place exponent of the original monic
coefficient multiplication norm.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalMonicPlaceIntegralCertificate

open_ipra
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow inverseAgreement determinant_unit_of_integral_inverse)
open RationalMonicScalarNorm (norm multiplicationMatrix agreementBit agreement_sound)
open RationalMonicPlaceProfile (profileCheck exponentSum determinant_profile_value)
open RationalPrimeValuation (value nonzero)
open RationalMonicPlaceValuation (detUnit)
open RationalSupMetric (denominatorOf)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianScalarIdentityDeterminant (identityTable)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bounded_reflection)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominatorSyntax (p A m : PTm n) : BFm n :=
  .all m (.all (Syn.shift m)
    (.not (.eq (rem (denominatorOf (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)))
      (Syn.shift (Syn.shift p))) zero)))

def denominatorBit (p A m : PTm n) : PTm n := bit (denominatorSyntax (var 0) (var 1) (var 2)) ![p,A,m]

theorem denominator_bit_sound (p A m : PTm n) (h : Γ ⊢[PRAAx] denominatorBit p A m ≐ one) :
    Γ ⊢[PRAAx] integralMatrix p A m := by
  have reflected := (bounded_reflection (denominatorSyntax (var 0) (var 1) (var 2)) ![p,A,m]).iffMp h
  simpa only [denominatorSyntax,formula,integralMatrix,integralRow,integral,dvd,Fm.subst_all,Fm.subst_imp,subst_neg,
    Fm.subst_eq,subst_lt,rem,subst_ap2,PTm.subst_zero,RationalSupMetric.subst_denominatorOf,subst_cell,Syn.subst_var,
    Syn.up_zero,Syn.up_succ,Syn.up_one,Syn.shift_var,Fin.succ_zero_eq_one,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using reflected

private def onAxis (A m : PTm n) : PTm n := RationalRowSpanGaussianEmbedding.matrix A m m

def inverseBit (A B m : PTm n) : PTm n :=
  agreementBit (matrixProduct (onAxis A m) (onAxis B m) m) (identityTable m) m

/-- The input comprises only the two numerical denominator checks and the
matrix multiplication check. -/
def unitCertificate (p A B m : PTm n) : Fm PTm n :=
  (denominatorBit p A m ≐ one) ⋏ (denominatorBit p B m ≐ one) ⋏ (inverseBit A B m ≐ one)

theorem unit_certificate_sound (p A B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] unitCertificate p A B m) : Γ ⊢[PRAAx] detUnit p A m :=
  determinant_unit_of_integral_inverse p A B m hp (denominator_bit_sound _ _ _ h.andE₁)
    (denominator_bit_sound _ _ _ h.andE₂.andE₁) (agreement_sound _ _ _ h.andE₂.andE₂)

theorem norm_profile_of_unit_certificates_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
      (prime (var 6) ⟶ unitCertificate (var 6) (var 2) (var 3) (var 8) ⟶
        unitCertificate (var 6) (var 4) (var 5) (var 8) ⟶
        profileCheck (multiplicationMatrix (var 0) (var 1) (var 8)) (var 2) (var 4) (var 6)
            (var 7) (var 8) ≐ one ⟶
        nonzero (norm (var 0) (var 1) (var 8)) ⋏
          ZT.eq (value (var 6) (norm (var 0) (var 1) (var 8))) (exponentSum (var 7) (var 8))) :=
  closeUniv 9 (.impI (.impI (.impI (.impI (determinant_profile_value _ _ _ _ _ _ Prf.hyp1.wk.wk
    (unit_certificate_sound _ _ _ _ Prf.hyp1.wk.wk Prf.hyp1.wk)
    (unit_certificate_sound _ _ _ _ Prf.hyp1.wk.wk Prf.hyp1) Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.RationalMonicPlaceIntegralCertificate
