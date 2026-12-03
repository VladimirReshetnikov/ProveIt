import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarNorm
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarDiagonalDeterminant

/-!
# A finite-place exponent for a computed monic norm

Test a presented factorization of the actual multiplication table by
comparing all computed cells. The diagonal model carries a prime-power
ratio in a numerical number of slots. Two outside factors contribute no
valuation when their computed determinants have signed exponent zero.
The output is the original rational norm's exponent, before taking either
of its two nonnegative parts for the rational prime product.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicPlaceValuation

open_ipra
open RationalPrimeValuation (value nonzero ratio value_power value_ratio value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalSupMetric (numeratorOf denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula (placeFactor)
open RationalMonicScalarNorm (norm multiplicationMatrix agreementBit agreement_sound)
open RationalGaussianEmbedding (embed embed_multiply embed_eq_iff)
open GaussianScalarDeterminant (scalarDet scalar_det_congr)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianScalarDiagonalDeterminant (diagonal diagonal_det)
open GaussianScalarDeterminantMultiplication (scalar_det_multiply)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalScalarPowerGaussianEmbedding (power power_embedding)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def onAxis (A m : PTm n) : PTm n := RationalRowSpanGaussianEmbedding.matrix A m m

/-- A unit test on the computed determinant itself. -/
def detUnit (p A m : PTm n) : Fm PTm n :=
  nonzero (determinant A m) ⋏ ZT.eq (value p (determinant A m)) (ZT.ofNat zero)

def factorization (A L R p a b t m : PTm n) : PTm n :=
  agreementBit (onAxis A m)
    (matrixProduct (onAxis L m)
      (matrixProduct (diagonal (embed (ratio p a b)) t m) (onAxis R m) m) m) m

/-- A verified equality of matrix cells reduces the actual rational
determinant to the product of both outer determinants and the diagonal
power. This equality is independent of the prime or unit assumptions. -/
theorem determinant_factorization (A L R p a b t m : PTm n)
    (ht : Γ ⊢[PRAAx] le t m) (h : Γ ⊢[PRAAx] factorization A L R p a b t m ≐ one) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (determinant A m)
      (RationalArithmetic.multiply (determinant L m)
        (RationalArithmetic.multiply (power (ratio p a b) t) (determinant R m))) := by
  have e := (scalar_det_congr _ _ _ (agreement_sound _ _ _ h)).eqTrans
    (scalar_det_multiply _ _ m)
  let D := diagonal (embed (ratio p a b)) t m
  have diag : Γ ⊢[PRAAx] scalarDet D m ≐ embed (power (ratio p a b) t) :=
    (diagonal_det _ _ _ ht).eqTrans (power_embedding _ _).eqSymm
  have inner := (scalar_det_multiply D (onAxis R m) m).eqTrans
    ((qmul_congr diag (determinant_embedding R m).eqSymm).eqTrans
      (embed_multiply (power (ratio p a b) t) (determinant R m)).eqSymm)
  exact (embed_eq_iff _ _).iffMp ((determinant_embedding A m).eqTrans
    (e.eqTrans ((qmul_congr (determinant_embedding L m).eqSymm inner).eqTrans
      (embed_multiply _ _).eqSymm)))

/-- The residue-degree multiplier is literal: a diagonal certificate
occupying t slots charges t times the signed exponent of the single
uniform factor. Further unit factors do not change this exponent. -/
theorem determinant_valuation (A L R p a b t m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le t m)
    (hl : Γ ⊢[PRAAx] detUnit p L m) (hr : Γ ⊢[PRAAx] detUnit p R m)
    (h : Γ ⊢[PRAAx] factorization A L R p a b t m ≐ one) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏
      ZT.eq (value p (determinant A m)) (ZT.ofNat t * (⟨a,b⟩ : ZT n)) := by
  let ratioPower := power (ratio p a b) t
  let tail := RationalArithmetic.multiply ratioPower (determinant R m)
  have hv := value_ratio p a b hp
  have xs : Γ ⊢[PRAAx] nonzero ratioPower ⋏
      ZT.eq (value p ratioPower) (ZT.ofNat t * value p (ratio p a b)) :=
    value_power p _ t hp hv.andE₁
  have rhs := value_multiply p ratioPower (determinant R m) hp xs.andE₁ hr.andE₁
  have all := value_multiply p (determinant L m) tail hp hl.andE₁ rhs.andE₁
  have actual := congr_value p (determinant A m) _ hp all.andE₁
    (determinant_factorization A L R p a b t m ht h)
  refine .andI actual.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq actual.andE₂, ZT.toZ_eq all.andE₂, ZT.toZ_add, ZT.toZ_eq hl.andE₂,
    ZT.toZ_eq rhs.andE₂, ZT.toZ_add, ZT.toZ_eq hr.andE₂, ZT.toZ_eq xs.andE₂,
    ZT.toZ_mul, ZT.toZ_eq hv.andE₂, ZT.toZ_mul]
  simp only [ZT.toZ_ofNat,Q.mk_zero,map_zero]
  ring

/-- The place theorem is applied to the degree-zero norm already
computed by the companion construction. -/
theorem norm_valuation (F G L R p a b t m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le t m)
    (hl : Γ ⊢[PRAAx] detUnit p L m) (hr : Γ ⊢[PRAAx] detUnit p R m)
    (h : Γ ⊢[PRAAx] factorization (multiplicationMatrix F G m) L R p a b t m ≐ one) :
    Γ ⊢[PRAAx] nonzero (norm F G m) ⋏
      ZT.eq (value p (norm F G m)) (ZT.ofNat t * (⟨a,b⟩ : ZT n)) :=
  determinant_valuation (multiplicationMatrix F G m) L R p a b t m hp ht hl hr h

/-- Both rational prime-product factors refer to the original norm.
Their exponents are the two parts of the same signed local charge. -/
theorem norm_place_factors (F G L R p a b t m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le t m)
    (hl : Γ ⊢[PRAAx] detUnit p L m) (hr : Γ ⊢[PRAAx] detUnit p R m)
    (h : Γ ⊢[PRAAx] factorization (multiplicationMatrix F G m) L R p a b t m ≐ one) :
    Γ ⊢[PRAAx] (placeFactor p (zabs (numeratorOf (norm F G m))) (denominatorOf (norm F G m)) ≐
      pw p (monus (t * a) (t * b))) ⋏
        (placeFactor p (denominatorOf (norm F G m)) (zabs (numeratorOf (norm F G m))) ≐
          pw p (monus (t * b) (t * a))) := by
  have hv := (norm_valuation F G L R p a b t m hp ht hl hr h).andE₂
  have scale : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat t * (⟨a,b⟩ : ZT n)) (⟨t * a,t * b⟩ : ZT n) := by
    apply ZT.derive
    rw [ZT.toZ_mul, ZT.toZ_ofNat]
    simp only [ZT.toZ, Q.mk_mul, map_mul]
    ring
  have signed := ZT.derive ((ZT.toZ_eq hv).trans (ZT.toZ_eq scale))
  exact .andI (RationalPrimeValuation.place_factor_of_value p _ _ hp signed)
    (RationalPrimeValuation.inverse_place_factor_of_value p _ _ hp signed)

theorem norm_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    (prime (var 4) ⟶ le (var 7) (var 8) ⟶ detUnit (var 4) (var 2) (var 8) ⟶
      detUnit (var 4) (var 3) (var 8) ⟶
      factorization (multiplicationMatrix (var 0) (var 1) (var 8)) (var 2) (var 3) (var 4)
          (var 5) (var 6) (var 7) (var 8) ≐ one ⟶
      nonzero (norm (var 0) (var 1) (var 8)) ⋏
        ZT.eq (value (var 4) (norm (var 0) (var 1) (var 8)))
          (ZT.ofNat (var 7) * (⟨var 5,var 6⟩ : ZT 9))) :=
  closeUniv 9 (.impI (.impI (.impI (.impI (.impI
    (norm_valuation _ _ _ _ _ _ _ _ _ Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk
      Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))))

end LeanProofs.IPRA.Analysis.RationalMonicPlaceValuation
