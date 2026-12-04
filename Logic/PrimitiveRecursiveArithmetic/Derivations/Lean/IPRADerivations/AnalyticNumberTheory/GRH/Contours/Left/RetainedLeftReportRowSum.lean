import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportCostAggregation
import IPRADerivations.Core.BlockRepeat

/-! Collect the literal left rows into their signed report-node blocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportRowSum

open_ipra
open LeanProofs.IPRA.BlockRepeat (repeatOffsetBody repeatOffsetData repeat_offset_at sum_repeat_offset_le)
open RetainedLeftReportCostAggregation (split_left_row_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compare the entire literal row sum with the two signed report sums.
Each noncentral report node is used at most `F` times per side, and the
center contributes its own positive-side node. -/
theorem left_row_sum_le_report (actual lower upper : PTm 2) (U B F p pLower pUpper : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hF : Γ ⊢[PRAAx] le one F)
    (hUB : Γ ⊢[PRAAx] le U (B*F))
    (low : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift U) ⟶ le
      (inst2 actual (monus (Syn.shift U) (succ (var 0))) (Syn.shift p))
      (inst2 lower (quo (var 0) (Syn.shift F)) (Syn.shift pLower))))
    (high : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pred U)) ⟶ le
      (inst2 actual (Syn.shift U+succ (var 0)) (Syn.shift p))
      (inst2 upper (quo (var 0) (Syn.shift F)) (Syn.shift pUpper))))
    (center : Γ ⊢[PRAAx] le (inst2 actual U p) (inst2 upper zero pUpper)) :
    Γ ⊢[PRAAx] le (ap2 (sumF actual) (two*U) p)
      (F*(ap2 (sumF lower) B pLower+ap2 (sumF upper) B pUpper)+inst2 upper zero pUpper) := by
  let sh (x : PTm n) := Syn.shift x
  let k : PTm (n+1) := var 0
  have atNode (report : PTm 2) (data : PTm n) (Δ : List (Fm PTm (n+1))) :
      Δ ⊢[PRAAx] inst2 (repeatOffsetBody report) k (repeatOffsetData (sh F) zero (sh data)) ≐
        inst2 report (quo k (sh F)) (sh data) :=
    (repeat_offset_at report (sh F) zero (sh data) k).eqTrans
      (congrInst2 report (congrAp2 quoF (zero_add k) (.eqRefl _)) (.eqRefl _))
  have cap (report : PTm 2) (data M : PTm n) (hM : Γ ⊢[PRAAx] le M (B*F)) :=
    sum_repeat_offset_le report B F zero M data hF (le_congr (zero_add M).eqSymm (.eqRefl _) hM)
  have lo := sum_le_params (rflBody actual) (repeatOffsetBody lower) (pairT U p)
    (repeatOffsetData F zero pLower) U (.allI (.impI (by
      let Δ := lt k (sh U) :: Γ.map Fm.shift
      have row : Δ ⊢[PRAAx] inst2 (rflBody actual) k (pairT (sh U) (sh p)) ≐
          inst2 actual (monus (sh U) (succ k)) (sh p) := by
        rw [inst2_rflBody]
        exact congrInst2 actual (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)
      have bound := le_congr row.eqSymm (atNode lower pLower Δ).eqSymm (low.allOpen.wk.impE .hyp0)
      simpa only [Δ,k,sh,Syn.shift,subst_pairT,BlockRepeat.subst_repeatOffsetData,PTm.subst_zero] using bound)))
  have hi := sum_le_params (offB actual) (repeatOffsetBody upper) (pairT (succ U) p)
    (repeatOffsetData F zero pUpper) (pred U) (.allI (.impI (by
      let Δ := lt k (sh (pred U)) :: Γ.map Fm.shift
      have row : Δ ⊢[PRAAx] inst2 (offB actual) k (pairT (succ (sh U)) (sh p)) ≐
          inst2 actual (sh U+succ k) (sh p) :=
        (inst2_offB_pair actual k (succ (sh U)) (sh p)).eqTrans
          (congrInst2 actual (by ipra_ring) (.eqRefl _))
      have bound := le_congr row.eqSymm (atNode upper pUpper Δ).eqSymm (high.allOpen.wk.impE .hyp0)
      simpa only [Δ,k,sh,Syn.shift,subst_pairT,BlockRepeat.subst_repeatOffsetData,
        PTm.subst_succ,PTm.subst_zero] using bound)))
  have short := le_trans (le_of_lt (Common.pred_lt (Common.pos_of_one_le hU))) hUB
  exact le_congr (split_left_row_sum actual U p hU).eqSymm (by ipra_ring)
    (add_le_add₂ (add_le_add₂ (le_trans lo (cap lower pLower U hUB)) center)
      (le_trans hi (cap upper pUpper (pred U) short)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportRowSum
