import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds

/-! # Finite Gaussian rational products with a uniform lower bound -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiniteLowerProduct

open_ipra
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalLowerBounds (lower lower_congr lower_from_representation product_lower)
open GaussianRationalReciprocal (qone)
open ComplexLogarithmRemainder (oneCode normSq_one)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorsLower (t : PTm 2) (N x B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ lower (inst2 t (var 0) (Syn.shift x)) one (Syn.shift B))

private def productLower (t : PTm 2) (N x B : PTm n) : Fm PTm n :=
  lower (qprod t N x) one (pw B N)

ipra_subst factorsLower [subst_up_shift', Syn.up_zero]
ipra_subst productLower

private theorem factor_at (t : PTm 2) (N x B i : PTm n)
    (h : Γ ⊢[PRAAx] factorsLower t N x B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lower (inst2 t i x) one B := by
  have read : Γ ⊢[PRAAx] lt i N ⟶ lower (inst2 t i x) one B := by
    simpa only [factorsLower,Fm.subst_imp,subst_lt,GaussianRationalLowerBounds.subst_lower,
      subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using h.allE i
  exact .impE read hi

private theorem lower_one : Γ ⊢[PRAAx] lower (qone : PTm n) one one :=
  lower_from_representation qone oneCode one one one (le_refl _) (le_refl _)
    (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))
    (le_congr (by ipra_ring) ((congrMul (one_mul one) normSq_one).eqTrans (one_mul _)).eqSymm (le_refl one))

private theorem step (t : PTm 2) (i x B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (ih : Γ ⊢[PRAAx] productLower t i x B) (hi : Γ ⊢[PRAAx] lower (inst2 t i x) one B) :
    Γ ⊢[PRAAx] productLower t (succ i) x B :=
  lower_congr (product_succ t i x).eqSymm (one_mul one) (pw_succ B i).eqSymm
    (product_lower _ _ _ _ _ _ (pw_one_le hB i) hB ih hi)

/-- The original product fold counts every occurrence, including the
empty case, and retains the reciprocal of the corresponding power. -/
theorem uniform_product_lower (t : PTm 2) (N x B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] factorsLower t N x B) :
    Γ ⊢[PRAAx] lower (qprod t N x) one (pw B N) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx] factorsLower t (Syn.shift N) (Syn.shift x) (Syn.shift B) := by
    simpa only [Fm.shift, Syn.shift, subst_factorsLower] using h.shift
  have hb := Order.shift_one_le hB
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      productLower t (var 0) (Syn.shift x) (Syn.shift B)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_productLower]
    · exact .impI (lower_congr (product_zero t x).eqSymm (.eqRefl _) (pw_zero B).eqSymm
        lower_one)
    · exact .impI (step t _ _ _ hb.wk.wk
        (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0))
        (factor_at t _ _ _ _ hs.wk.wk Prf.hyp0))
  have last : Γ ⊢[PRAAx] le N N ⟶ productLower t N x B := by
    simpa only [Fm.subst_imp, subst_le, subst_productLower, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      using all.allE N
  exact last.impE (le_refl N)

end LeanProofs.IPRA.Analysis.GaussianRationalFiniteLowerProduct
