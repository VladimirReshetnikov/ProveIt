import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductFormula

/-!
# The finite prime product for a nonzero rational determinant

A presented multiplication table for an element of a coefficient field
produces a rational norm candidate by the actual scalar determinant.
Apply the rational finite product formula to its decoded numerator and
denominator. Nonvanishing of its Gaussian image proves the numerator
guard on the same rational code.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeProduct

open_ipra
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_zero_iff)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalGaussianEmbedding (scalarZero)
open GaussianRationalHorner (qzero)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductFormula
  (placeProduct rational_code_product_formula rational_code_product_le)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem equal_zero_of_zero_absolute (x : PTm n)
    (h : Γ ⊢[PRAAx] zabs (numeratorOf x) ≐ zero) : Γ ⊢[PRAAx] RationalArgmin.rationalEq x scalarZero := by
  let a := numeratorOf x
  have lhs : Γ ⊢[PRAAx] le a.pos a.neg := Common.add_eq_zero_left h
  have rhs : Γ ⊢[PRAAx] le a.neg a.pos := Common.add_eq_zero_left ((add_comm _ _).eqTrans h)
  have noNum : Γ ⊢[PRAAx] ZT.eq a (ZT.ofNat zero) := by
    change Γ ⊢[PRAAx] a.pos + zero ≐ zero + a.neg
    exact (add_zero _).eqTrans ((le_antisymm lhs rhs).eqTrans (zero_add _).eqSymm)
  have scalarNum := ZT.toZ_eq (RationalGaussianEmbedding.scalar_zero_represents (Γ := Γ) one)
  apply RationalArithmetic.value_equality
  apply ZT.derive
  have noNumValue := ZT.toZ_eq noNum
  simp [RationalArithmetic.represents,ZT.toZ_mul,ZT.toZ_ofNat] at scalarNum
  simp [a,ZT.toZ_ofNat] at noNumValue
  simp [ZT.toZ_mul,ZT.toZ_ofNat,noNumValue,← scalarNum]

theorem determinant_numerator_positive (A m : PTm n)
    (h : Γ ⊢[PRAAx] neg (GaussianScalarDeterminant.scalarDet
      (RationalRowSpanGaussianEmbedding.matrix A m m) m ≐ qzero)) :
    Γ ⊢[PRAAx] le one (zabs (numeratorOf (determinant A m))) := by
  let d := determinant A m
  refine .orE (zero_or_succ (zabs (numeratorOf d))) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
  exact .botE _ (.impE h.wk ((determinant_zero_iff A m).iffMp (equal_zero_of_zero_absolute d Prf.hyp0)))

/-- The prime cutoff may omit numerator primes. -/
theorem determinant_prime_product_le (A m N : PTm n)
    (h : Γ ⊢[PRAAx] neg (GaussianScalarDeterminant.scalarDet
      (RationalRowSpanGaussianEmbedding.matrix A m m) m ≐ qzero))
    (hd : Γ ⊢[PRAAx] lt (denominatorOf (determinant A m)) N) : Γ ⊢[PRAAx]
    le (denominatorOf (determinant A m) * placeProduct N (zabs (numeratorOf (determinant A m))) (denominatorOf (determinant A m)))
      (zabs (numeratorOf (determinant A m)) * placeProduct N (denominatorOf (determinant A m)) (zabs (numeratorOf (determinant A m)))) :=
  rational_code_product_le _ _ (determinant_numerator_positive A m h) hd

/-- One uniform primitive-recursive cutoff contains both supports. -/
def cutoff (A m : PTm n) : PTm n := succ (zabs (numeratorOf (determinant A m)) + denominatorOf (determinant A m))

theorem determinant_prime_product_formula (A m : PTm n)
    (h : Γ ⊢[PRAAx] neg (GaussianScalarDeterminant.scalarDet
      (RationalRowSpanGaussianEmbedding.matrix A m m) m ≐ qzero)) : Γ ⊢[PRAAx]
    zabs (numeratorOf (determinant A m)) *
        placeProduct (cutoff A m) (denominatorOf (determinant A m)) (zabs (numeratorOf (determinant A m))) ≐
      denominatorOf (determinant A m) *
        placeProduct (cutoff A m) (zabs (numeratorOf (determinant A m))) (denominatorOf (determinant A m)) :=
  rational_code_product_formula _ _ (determinant_numerator_positive A m h)
    (Order.lt_succ_of_le (le_add_right _ _)) (Order.lt_succ_of_le (le_add_left _ _))

theorem determinant_prime_product_formula_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (neg (GaussianScalarDeterminant.scalarDet
      (RationalRowSpanGaussianEmbedding.matrix (var 0) (var 1) (var 1)) (var 1) ≐ qzero) ⟶
      zabs (numeratorOf (determinant (var 0) (var 1))) *
          placeProduct (cutoff (var 0) (var 1)) (denominatorOf (determinant (var 0) (var 1)))
            (zabs (numeratorOf (determinant (var 0) (var 1)))) ≐
        denominatorOf (determinant (var 0) (var 1)) *
          placeProduct (cutoff (var 0) (var 1)) (zabs (numeratorOf (determinant (var 0) (var 1))))
            (denominatorOf (determinant (var 0) (var 1)))) :=
  closeUniv 2 (.impI (determinant_prime_product_formula _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeProduct
