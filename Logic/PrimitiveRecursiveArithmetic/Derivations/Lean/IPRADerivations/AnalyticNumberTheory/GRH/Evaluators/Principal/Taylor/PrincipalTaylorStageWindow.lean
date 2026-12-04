import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedLocalComparisonSchedule

/-! Recover a geometric sampling window from an arbitrary sufficiently
late original principal Taylor stage. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorStageWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open RetainedLocalComparisonSchedule (scale degreeStage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paddedRadius (q J s R k : PTm n) : PTm n := R+monus (pred (binaryLength k)) (scale q J s R)

/-- Around the literal stage `k`, the computed sampling scale is the
preceding power of two. The original query bounds also fit that scale. -/
theorem window (q J s R k : PTm n) (hk : Γ ⊢[PRAAx] lt (degreeStage q J s R) k) :
    let R' := paddedRadius q J s R k
    let u := scale q J s R'
    Γ ⊢[PRAAx] le R R' ⋏ le (unit u) k ⋏ le k (unit (succ u)) := by
  let base := scale q J s R
  let ell := binaryLength k
  let u := pred ell
  let R' := paddedRadius q J s R k
  have lower : Γ ⊢[PRAAx] lt base ell := (lt_or_le base ell).orE Prf.hyp0 (by
    have small := le_trans (binary_length_correct (Γ := le ell base :: Γ) k).andE₁ (unit_monotone Prf.hyp0)
    exact not_succ_le_self (unit base) _ (le_trans hk.wk small))
  have ellPos : Γ ⊢[PRAAx] le one ell := le_trans (Common.one_le_succ base) lower
  have ellEq : Γ ⊢[PRAAx] ell ≐ succ u := Common.pos_of_one_le ellPos
  have base_le : Γ ⊢[PRAAx] le base u :=
    Order.le_of_lt_succ (le_congr (.eqRefl _) ellEq lower)
  have pad : Γ ⊢[PRAAx] scale q J s R' ≐ base+monus u base := by
    change Γ ⊢[PRAAx] ((q+one)+(J+num 12))+(s+(R+monus u base)+num 1024) ≐
      ((q+one)+(J+num 12))+(s+R+num 1024)+monus u base
    ipra_ring
  have scaleEq := pad.eqTrans (eq_add_of_le base_le).eqSymm
  have previous : Γ ⊢[PRAAx] lt u ell := Common.pred_lt ellEq
  have above : Γ ⊢[PRAAx] le (unit u) k := (le_total (unit u) k).orE Prf.hyp0 (by
    exact .botE _ (.impE (binary_length_minimal k u previous).wk Prf.hyp0))
  have below := (binary_length_correct (Γ := Γ) k).andE₁
  exact .andI (le_add_right R _) (.andI
    (le_congr (congrAp2 powF scaleEq (.eqRefl two)).eqSymm (.eqRefl _) above)
    (le_congr (.eqRefl _) (congrAp2 powF (ellEq.eqTrans (congrSucc scaleEq.eqSymm)) (.eqRefl two)) below))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorStageWindow
