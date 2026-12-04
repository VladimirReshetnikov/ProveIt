import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct

/-!
# Cleared margins for actual Gaussian-rational sample products

The Gaussian-rational fold normalizes its intermediate products. Its
squared norm still has an exact numerator and denominator obtained by
multiplying the corresponding cleared data for the individual samples.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianSampleProductMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalProductWitness (normNumerator normDenominator norm_multiply norm_represents qnormSq_congr
  subst_normNumerator subst_normDenominator)
open GaussianRationalMetric (qnormSq qnormSq_represents comparison_to_cleared comparison_of_cleared
  squaredTolerance squared_tolerance_represents)
open GaussianRationalHorner (scalar_congr positive_product)
open GaussianRationalL1 (raw_den_positive)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiply the natural squared norms of the actual cleared samples. -/
def normNumeratorProduct (f : PTm 2) (N x : PTm n) : PTm n :=
  ap2 (prodF (normNumerator f)) N x

/-- Independently multiply the positive squared denominators. -/
def normDenominatorProduct (f : PTm 2) (N x : PTm n) : PTm n :=
  ap2 (prodF (normDenominator f)) N x

private def normProductLaw (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  RationalArithmetic.represents (qnormSq (qprod f N x))
    (ZT.ofNat (normNumeratorProduct f N x)) (normDenominatorProduct f N x)

ipra_subst normNumeratorProduct
ipra_subst normDenominatorProduct
ipra_subst normProductLaw

private theorem num_succ (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] normNumeratorProduct f (succ N) x ≐
      normNumeratorProduct f N x * normNumerator (inst2 f N x) := by
  simpa only [normNumeratorProduct, inst2, subst_normNumerator] using
    prod_succ (Γ := Γ) (normNumerator f) N x

private theorem den_succ (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] normDenominatorProduct f (succ N) x ≐
      normDenominatorProduct f N x * normDenominator (inst2 f N x) := by
  simpa only [normDenominatorProduct, inst2, subst_normDenominator] using
    prod_succ (Γ := Γ) (normDenominator f) N x

private theorem law_zero (f : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] normProductLaw f zero x := by
  have h := qnormSq_represents (Γ := Γ) qone ComplexLogarithmRemainder.oneCode one (le_refl _)
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))
  apply scalar_congr (qnormSq_congr (product_zero f x)).eqSymm (h := h)
  · apply ZT.derive
    simp only [ZT.toZ_ofNat, normNumeratorProduct]
    rw [natEq (ComplexLogarithmRemainder.normSq_one (Γ := Γ) (n := n)),
      natEq (prod_zero (Γ := Γ) (normNumerator f) x)]
  · exact (one_mul one).eqTrans (prod_zero _ _).eqSymm

private theorem law_succ (f : PTm 2) (N x : PTm n)
    (ih : Γ ⊢[PRAAx] normProductLaw f N x) : Γ ⊢[PRAAx] normProductLaw f (succ N) x := by
  have h := RationalRepresentations.represents_multiply (Γ := Γ) _ _ _ _ _ _
    ih (norm_represents (inst2 f N x))
  have product := (qnormSq_congr (product_succ (Γ := Γ) f N x)).eqTrans (norm_multiply _ _)
  apply scalar_congr product.eqSymm (h := h)
  · apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    rw [natEq (num_succ (Γ := Γ) f N x)]
    ipra_simps
  · exact (den_succ f N x).eqSymm

/-- The norm of the actual Gaussian product has the computed natural
representation, for any factor body and any finite prefix. -/
theorem norm_product_represents (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (qnormSq (qprod f N x))
      (ZT.ofNat (normNumeratorProduct f N x)) (normDenominatorProduct f N x) := by
  have all : Γ ⊢[PRAAx] .all (normProductLaw f (var 0) (Syn.shift x)) := by
    ipra_qfind [subst_normProductLaw]
    · exact law_zero f x
    · exact law_succ f _ _ Prf.hyp0
  change Γ ⊢[PRAAx] normProductLaw f N x
  simpa only [subst_normProductLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

/-- Each independently decoded denominator, and their actual product, is positive. -/
theorem norm_denominator_product_positive (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] le one (normDenominatorProduct f N x) := by
  have all : Γ ⊢[PRAAx] .all (le one (normDenominatorProduct f (var 0) (Syn.shift x))) := by
    ipra_qfind (le_QF _ _) [subst_le, subst_normDenominatorProduct]
    · exact le_congr (.eqRefl one) (prod_zero _ _).eqSymm (le_refl _)
    · exact le_congr (.eqRefl one) (den_succ f _ _).eqSymm
        (positive_product _ _ Prf.hyp0 (positive_product _ _ (raw_den_positive _) (raw_den_positive _)))
  simpa only [subst_le, subst_normDenominatorProduct, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

/-- A lower certificate for the norm of the actual product is exactly a
comparison of the two computed natural products at the given rational margin. -/
theorem product_margin_iff (f : PTm 2) (N x A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] Fm.iff
      (RationalArgmin.rationalLE (squaredTolerance A B) (qnormSq (qprod f N x)))
      (le ((A*A)*normDenominatorProduct f N x) ((B*B)*normNumeratorProduct f N x)) := by
  have ht := squared_tolerance_represents A B hB
  have hp := norm_product_represents (Γ := Γ) f N x
  have hD := norm_denominator_product_positive (Γ := Γ) f N x
  have hB₂ := positive_product _ _ hB hB
  refine .iffI (.impI ?_) (.impI ?_)
  · exact le_congr (mul_comm _ _) (mul_comm _ _)
      (comparison_to_cleared _ _ (A*A) (normNumeratorProduct f N x) (B*B)
        (normDenominatorProduct f N x) ht.wk hp.wk Prf.hyp0)
  · exact comparison_of_cleared _ _ (A*A) (normNumeratorProduct f N x) (B*B)
      (normDenominatorProduct f N x) hB₂.wk hD.wk ht.wk hp.wk
      (le_congr (mul_comm _ _) (mul_comm _ _) Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianSampleProductMargin
