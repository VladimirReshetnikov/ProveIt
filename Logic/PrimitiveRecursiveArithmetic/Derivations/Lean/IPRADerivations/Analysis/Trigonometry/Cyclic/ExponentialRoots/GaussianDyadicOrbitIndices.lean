import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower

/-! # Dyadic indices for finite circle moments -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianDyadicOrbitIndices

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_eq_succ_pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def oddPart (j : PTm n) : PTm n := quo j (pw two (val two j))
def stride (k j : PTm n) : PTm n := pw two (monus k (val two j))

ipra_subst oddPart
ipra_subst stride

theorem size (k : PTm n) : Γ ⊢[PRAAx] pw two (succ k) ≐ two*pw two k :=
  (pw_succ two k).eqTrans (mul_comm _ _)

private theorem factorization (j : PTm n) : Γ ⊢[PRAAx] j ≐ pw two (val two j)*oddPart j :=
  cof_eq (le_refl two)

theorem cofactor_odd (j : PTm n) (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] rem (oddPart j) two ≐ one :=
  AnalyticNumberTheory.PhiLower.two_cofactor_odd (Common.pos_of_one_le hj)

theorem cofactor_le (j : PTm n) : Γ ⊢[PRAAx] le (oddPart j) j := by
  have hP : Γ ⊢[PRAAx] le one (pw two (val two j)) := pw_one_le Common.one_le_two _
  exact le_congr (one_mul _) (factorization j).eqSymm (mul_le_mul_right (oddPart j) hP)

theorem stride_le (k j : PTm n) : Γ ⊢[PRAAx] le (stride k j) (pw two k) :=
  pw_le_pw_exp Common.one_le_two (Common.monus_le_self _ _)

private theorem valuation_le (k j : PTm n) (hj : Γ ⊢[PRAAx] le one j)
    (hjM : Γ ⊢[PRAAx] lt j (pw two (succ k))) :
    Γ ⊢[PRAAx] le (val two j) k := by
  have hU : Γ ⊢[PRAAx] le one (oddPart j) :=
    Common.one_le_of_pos (cof_eq_succ_pred (le_refl two) (Common.pos_of_one_le hj))
  have hvj : Γ ⊢[PRAAx] le (pw two (val two j)) j :=
    le_congr (Common.mul_one_right _) (factorization j).eqSymm
      (mul_le_mul_left (pw two (val two j)) hU)
  refine .orE (lt_or_le k (val two j)) ?_ Prf.hyp0
  exact le_lt_absurd _ (le_trans (pw_le_pw_exp Common.one_le_two Prf.hyp0) hvj.wk) hjM.wk

/-- A positive degree below the full dyadic sample count has a stride
that sends its exponent to an odd multiple of the half-count. -/
theorem stride_product (k j : PTm n) (hj : Γ ⊢[PRAAx] le one j)
    (hjM : Γ ⊢[PRAAx] lt j (pw two (succ k))) :
    Γ ⊢[PRAAx] j*stride k j ≐ pw two k*oddPart j := by
  let v := val two j
  let ℓ := monus k v
  have vk : Γ ⊢[PRAAx] k ≐ v+ℓ := eq_add_of_le (valuation_le k j hj hjM)
  have exponent : Γ ⊢[PRAAx] pw two v*pw two ℓ ≐ pw two k :=
    (pw_add two v ℓ).eqSymm.eqTrans (congrAp2 powF vk.eqSymm (.eqRefl two))
  exact (congrMul (factorization j) (.eqRefl (stride k j))).eqTrans
    ((show Γ ⊢[PRAAx] (pw two v*oddPart j)*pw two ℓ ≐ (pw two v*pw two ℓ)*oddPart j
        by ipra_ring).eqTrans (congrMul exponent (.eqRefl (oddPart j))))

end LeanProofs.IPRA.Analysis.GaussianDyadicOrbitIndices
