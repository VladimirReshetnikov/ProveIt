import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductDeterminant

/-!
# A finite-precision change of basis for a rational determinant

Compare the actual products EA and DE at a precision computed from DE.
Multiplicativity and cancellation of the signed exponent of det E then
transfer the valuation of det D to det A.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeConjugation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open RationalNormalForm (absolute_scale_right denominator_positive)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply multiply_value product_denominator_positive)
open RationalPrimeValuation (value nonzero value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalDeterminantPrimeCongruence (referenceResidueBit determinant_valuation_of_reference)
open RationalMatrixProductDeterminant (product determinant_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem nonzero_right_of_product (x y : PTm n) (h : Γ ⊢[PRAAx] nonzero (multiply x y)) :
    Γ ⊢[PRAAx] nonzero y := by
  let Y := zabs (numeratorOf y)
  let z := multiply x y
  let D := RationalArithmetic.productDenominator x y
  have e : Γ ⊢[PRAAx] (zabs (numeratorOf x) * Y) * denominatorOf z ≐ zabs (numeratorOf z) * D :=
    (congrMul (Foundations.GapDecision.zabs_mul (numeratorOf x) (numeratorOf y)).eqSymm (.eqRefl _)).eqTrans
      ((absolute_scale_right _ _).eqSymm.eqTrans
        ((zabs_congr (ZT.toZ_eq (multiply_value x y))).eqTrans (absolute_scale_right _ _)))
  refine .orE (zero_or_succ Y) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
  have zz : (Y ≐ zero) :: Γ ⊢[PRAAx] (zabs (numeratorOf x) * Y) * denominatorOf z ≐ zero :=
    (congrMul ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans (zero_mul _)
  exact .botE _ (lt_irrefl zero _
    (le_congr (.eqRefl _) (e.wk.eqSymm.eqTrans zz)
      (RationalAlgebra.positive_product h.wk (product_denominator_positive x y))))

/-- Check the actual product tables at the precision needed to preserve
the nonzero determinant of the right-hand product. -/
def conjugationBit (p A D E m : PTm n) : PTm n :=
  referenceResidueBit p (product E A m) (product D E m) m

theorem determinant_valuation_of_conjugation (p A D E m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] nonzero (determinant D m)) (he : Γ ⊢[PRAAx] nonzero (determinant E m))
    (h : Γ ⊢[PRAAx] conjugationBit p A D E m ≐ one) :
    Γ ⊢[PRAAx] nonzero (determinant A m) ⋏ ZT.eq (value p (determinant A m)) (value p (determinant D m)) := by
  let a := determinant A m
  let d := determinant D m
  let e := determinant E m
  let L := determinant (product E A m) m
  let R := determinant (product D E m) m
  have rv := value_multiply p d e hp hd he
  have r := congr_value p R (multiply d e) hp rv.andE₁ (determinant_product D E m)
  have lr := determinant_valuation_of_reference p (product E A m) (product D E m) m hp r.andE₁ h
  have eq := determinant_product (Γ := Γ) E A m
  have lp := congr_value p (multiply e a) L hp lr.andE₁ (Prf.eqSymm eq)
  have na := nonzero_right_of_product e a lp.andE₁
  have lv := value_multiply p e a hp he na
  refine .andI na (ZT.derive ?_)
  have left := (ZT.toZ_eq lv.andE₂).symm.trans
    ((ZT.toZ_eq lp.andE₂).trans (ZT.toZ_eq lr.andE₂))
  have right := (ZT.toZ_eq r.andE₂).trans (ZT.toZ_eq rv.andE₂)
  have same := left.trans right
  simp only [ZT.toZ_add] at same
  linear_combination same

theorem actual_determinant_conjugation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (prime (var 0) ⟶ nonzero (determinant (var 2) (var 4)) ⟶ nonzero (determinant (var 3) (var 4)) ⟶
      conjugationBit (var 0) (var 1) (var 2) (var 3) (var 4) ≐ one ⟶
      nonzero (determinant (var 1) (var 4)) ⋏
        ZT.eq (value (var 0) (determinant (var 1) (var 4))) (value (var 0) (determinant (var 2) (var 4)))) :=
  closeUniv 5 (.impI (.impI (.impI (.impI
    (determinant_valuation_of_conjugation _ _ _ _ _ Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeConjugation
