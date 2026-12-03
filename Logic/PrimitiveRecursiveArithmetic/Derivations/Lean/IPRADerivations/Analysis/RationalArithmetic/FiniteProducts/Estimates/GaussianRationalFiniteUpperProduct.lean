import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal

/-! # A uniform upper norm bound on the exact finite product -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFiniteUpperProduct

open_ipra
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product qone_bounded)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorsBounded (body : PTm 2) (N x A B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ bounded (inst2 body (var 0) (Syn.shift x)) (Syn.shift A) (Syn.shift B))

private def productBound (body : PTm 2) (N x A B : PTm n) : Fm PTm n :=
  bounded (qprod body N x) (pw A N) (pw B N)

ipra_subst factorsBounded [subst_up_shift', Syn.up_zero]
ipra_subst productBound

private theorem factor_at (body : PTm 2) (N x A B i : PTm n)
    (h : Γ ⊢[PRAAx] factorsBounded body N x A B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] bounded (inst2 body i x) A B := by
  have read : Γ ⊢[PRAAx] lt i N ⟶ bounded (inst2 body i x) A B := by
    simpa only [factorsBounded,Fm.subst_imp,subst_lt,subst_bounded,subst_inst2,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  exact read.impE hi

private theorem step (body : PTm 2) (i x A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (ih : Γ ⊢[PRAAx] productBound body i x A B) (hi : Γ ⊢[PRAAx] bounded (inst2 body i x) A B) :
    Γ ⊢[PRAAx] productBound body (succ i) x A B :=
  bound_congr (product_succ body i x).eqSymm (pw_succ A i).eqSymm (pw_succ B i).eqSymm
    (bounded_product _ _ _ _ _ _ (pw_one_le hB i) hB ih hi)

/-- Multiplying all N actual factor values multiplies their norm bounds,
including the empty product at N=0. -/
theorem uniform_product_bound (body : PTm 2) (N x A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] factorsBounded body N x A B) :
    Γ ⊢[PRAAx] bounded (qprod body N x) (pw A N) (pw B N) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx] factorsBounded body (Syn.shift N) (Syn.shift x) (Syn.shift A) (Syn.shift B) := by
    simpa only [Fm.shift, Syn.shift, subst_factorsBounded] using h.shift
  have hb := Order.shift_one_le hB
  have all : Γ ⊢[PRAAx] .all (le (var 0) (Syn.shift N) ⟶
      productBound body (var 0) (Syn.shift x) (Syn.shift A) (Syn.shift B)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [subst_le, subst_productBound]
    · exact .impI (bound_congr (product_zero body x).eqSymm (pw_zero A).eqSymm (pw_zero B).eqSymm qone_bounded)
    · exact .impI (step body _ _ _ _ hb.wk.wk
        (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0))
        (factor_at body _ _ _ _ _ hs.wk.wk Prf.hyp0))
  have last : Γ ⊢[PRAAx] le N N ⟶ productBound body N x A B := by
    simpa only [Fm.subst_imp, subst_le, subst_productBound, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      using all.allE N
  exact last.impE (le_refl N)

end LeanProofs.IPRA.Analysis.GaussianRationalFiniteUpperProduct
