import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct

/-!
# Conjugation of literal finite Gaussian sums and products

Conjugate the source terms of the existing finite operations and prove
that this gives the same code as conjugating the final observation.
The recurrences are the original primitive-recursive recurrences.
-/

namespace LeanProofs.IPRA.Analysis.GaussianRationalConjugationFiniteOperations

open_ipra exports
open GaussianRationalConjugation (point subst_point point_congr point_zero point_one point_add point_mul)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The finite body with its value conjugated. -/
def pointBody (f : PTm 2) : PTm 2 := point f

theorem point_body_at (f : PTm 2) (i x : PTm n) :
    inst2 (pointBody f) i x = point (inst2 f i x) := by
  simp only [inst2, pointBody, subst_point]

open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (subst_sum)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum renaming sum → gaussianSum, sum_zero → gaussianSum_zero, sum_succ → gaussianSum_succ

private def sumLaw (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  point (gaussianSum f N x) ≐ gaussianSum (pointBody f) N x

ipra_subst sumLaw [subst_point, subst_sum]

private theorem sumLaw_step (f : PTm 2) (j x : PTm n) (h : Γ ⊢[PRAAx] sumLaw f j x) :
    Γ ⊢[PRAAx] sumLaw f (succ j) x := by
  have next := gaussianSum_succ (Γ := Γ) (pointBody f) j x
  rw [point_body_at] at next
  exact (point_congr (gaussianSum_succ f j x)).eqTrans
    ((point_add _ _).eqTrans ((qadd_congr h (.eqRefl _)).eqTrans next.eqSymm))

/-- Conjugating the value of a literal finite sum conjugates each summand. -/
theorem point_sum (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] point (gaussianSum f N x) ≐ gaussianSum (pointBody f) N x := by
  have all : Γ ⊢[PRAAx] .all (sumLaw f (var 0) (Syn.shift x)) := by
    ipra_qfind [subst_sumLaw]
    · exact (point_congr (gaussianSum_zero (Γ := Γ) f x)).eqTrans
        (point_zero.eqTrans (gaussianSum_zero (pointBody f) x).eqSymm)
    · exact sumLaw_step f _ _ Prf.hyp0
  change Γ ⊢[PRAAx] sumLaw f N x
  simpa only [subst_sumLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

private def productLaw (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  point (qprod f N x) ≐ qprod (pointBody f) N x

ipra_subst productLaw [subst_point, subst_qprod]

private theorem productLaw_step (f : PTm 2) (j x : PTm n) (h : Γ ⊢[PRAAx] productLaw f j x) :
    Γ ⊢[PRAAx] productLaw f (succ j) x := by
  have next := product_succ (Γ := Γ) (pointBody f) j x
  rw [point_body_at] at next
  exact (point_congr (product_succ f j x)).eqTrans
    ((point_mul _ _).eqTrans ((qmul_congr h (.eqRefl _)).eqTrans next.eqSymm))

/-- Conjugating the value of a literal finite product conjugates each factor. -/
theorem point_product (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] point (qprod f N x) ≐ qprod (pointBody f) N x := by
  have all : Γ ⊢[PRAAx] .all (productLaw f (var 0) (Syn.shift x)) := by
    ipra_qfind [subst_productLaw]
    · exact (point_congr (product_zero (Γ := Γ) f x)).eqTrans
        (point_one.eqTrans (product_zero (pointBody f) x).eqSymm)
    · exact productLaw_step f _ _ Prf.hyp0
  change Γ ⊢[PRAAx] productLaw f N x
  simpa only [subst_productLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

end LeanProofs.IPRA.Analysis.GaussianRationalConjugationFiniteOperations
