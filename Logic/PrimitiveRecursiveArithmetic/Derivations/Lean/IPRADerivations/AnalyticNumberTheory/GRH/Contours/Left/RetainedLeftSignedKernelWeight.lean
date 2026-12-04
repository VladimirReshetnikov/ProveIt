import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftKernelBinBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftMaskedPoleFold

/-! The original high- and low-bin kernel bounds cover every stored
weight on the exact original signed refined left edge. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftSignedKernelWeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedLeftBinWeights (weightNumerator weightDenominator subst_weightDenominator)
open RetainedLeftContourFold (weightRows subst_weightRows)
open RetainedLeftKernelBinBounds (actual_left_low_bin_weight actual_left_high_bin_weight)
open RetainedLeftMaskedPoleFold (signedWeightBounds)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftReportCellTransport (reportIndex)
open RetainedLeftReportCostAggregation (subst_meshDenominator subst_leftNumerator subst_heightNumerator)
open RetainedLeftWeightedLocalRows (assignedBinWeight subst_assignedBinWeight)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem side_weight_at (p k y h J H R N a b A j : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (select : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] ltBit j U ≐ if top then zero else one)
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le H h)
    (hHpos : Γ ⊢[PRAAx] le one H) (hscale : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) (clock : Γ ⊢[PRAAx] le (num 64*pw (y+h) (num 3)) (unit p)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let C := ceilingNumerator k y
    let D := unit k*weightDenominator J
    Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L U) j) (C*assignedBinWeight J H R F U j) (S*D) := by
  intro Q F S L U C D
  let t := quo (reportIndex F j U top) Q
  have bound : Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L U) j) (C*weightNumerator J H t) (S*D) := by
    refine .orE (lt_or_le t H) ?_ ?_
    · exact (actual_left_low_bin_weight p k y h J H R N a b A j top hy.wk hh.wk hA.wk hN.wk ha.wk hb.wk hj.wk
        side.wk .hyp0 hsmall.wk hH.wk hscale.wk hp.wk clock.wk).andE₂
    · have high : le H t :: Γ ⊢[PRAAx] le one t ⋏ le H t := .andI (le_trans hHpos.wk .hyp0) .hyp0
      exact (actual_left_high_bin_weight p k y h J H R N a b A j top hy.wk hh.wk hA.wk hN.wk ha.wk hb.wk hj.wk
        side.wk high hsmall.wk hscale.wk hp.wk).andE₂
  have read : Γ ⊢[PRAAx] assignedBinWeight J H R F U j ≐ weightNumerator J H t := by
    cases top
    · exact sel_one select
    · exact sel_zero select
  exact bound_congr (.eqRefl _) (congrMul (.eqRefl C) read.eqSymm) (.eqRefl _) bound

private theorem signed_weight_at (p k y h J H R N a b A j : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le H h)
    (hHpos : Γ ⊢[PRAAx] le one H) (hscale : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) (clock : Γ ⊢[PRAAx] le (num 64*pw (y+h) (num 3)) (unit p)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let C := ceilingNumerator k y
    let D := unit k*weightDenominator J
    Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L U) j) (C*assignedBinWeight J H R F U j) (S*D) := by
  intro Q F S L U C D
  refine .orE (lt_or_le j U) ?_ ?_
  · let Δ := lt j U :: Γ
    have below : Δ ⊢[PRAAx] lt j U := .hyp0
    exact side_weight_at p k y h J H R N a b A j false hy.wk hh.wk hA.wk hN.wk ha.wk hb.wk hj.wk
      (le_of_lt below) ((lt_bit_one_iff _ _).iffMpr below) hsmall.wk hH.wk hHpos.wk hscale.wk hp.wk clock.wk
  · let Δ := le U j :: Γ
    have above : Δ ⊢[PRAAx] le U j := .hyp0
    have zeroBit : Δ ⊢[PRAAx] ltBit j U ≐ zero := by
      refine .orE (lt_bit_cases j U) .hyp0 ?_
      exact .botE _ (le_lt_absurd _ above.wk ((lt_bit_one_iff _ _).wk.iffMp .hyp0))
    exact side_weight_at p k y h J H R N a b A j true hy.wk hh.wk hA.wk hN.wk ha.wk hb.wk hj.wk
      above zeroBit hsmall.wk hH.wk hHpos.wk hscale.wk hp.wk clock.wk

/-- Every literal stored weight has the assigned signed bin weight and
the same computed three-eighths amplitude and mesh denominator. -/
theorem actual_left_signed_weight_bounds (p k y h J H R N a b A : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le a N) (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hsmall : Γ ⊢[PRAAx] le (num 8*h) y) (hH : Γ ⊢[PRAAx] le H h)
    (hHpos : Γ ⊢[PRAAx] le one H) (hscale : Γ ⊢[PRAAx] le y (h*H))
    (hp : Γ ⊢[PRAAx] le (num 3) p) (clock : Γ ⊢[PRAAx] le (num 64*pw (y+h) (num 3)) (unit p)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let C := ceilingNumerator k y
    let D := unit k*weightDenominator J
    let T := weightRows p y h S L U
    Γ ⊢[PRAAx] signedWeightBounds J H R F U T C (S*D) := by
  intro Q F S L U C D T
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh (two*U)) :: Γ.map Fm.shift
  let Q' := reportHeightDivisions (sh R)
  let U' := sh A*heightNumerator (sh J) (sh N) Q' (sh b)
  have live : Δ ⊢[PRAAx] lt j (two*U') := by
    simpa only [Δ,sh,Syn.shift,U,U',Q,Q',PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
      subst_heightNumerator,subst_reportHeightDivisions] using (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh (two*U)))
  have hb' : Δ ⊢[PRAAx] le (sh b) Q' := by
    simpa only [Δ,sh,Syn.shift,Q',subst_reportHeightDivisions] using (Order.shift_le hb).wk
  have small : Δ ⊢[PRAAx] le (num 8*sh h) (sh y) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using hsmall.shift.wk
  have hscale' : Δ ⊢[PRAAx] le (sh y) (sh h*sh H) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hscale.shift.wk
  have hp' : Δ ⊢[PRAAx] le (num 3) (sh p) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_zero,PTm.subst_succ] using hp.shift.wk
  have clock' : Δ ⊢[PRAAx] le (num 64*pw (sh y+sh h) (num 3)) (unit (sh p)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_add,PTm.subst_num,
      PTm.subst_succ,PTm.subst_zero,pw,subst_ap2,subst_unit] using clock.shift.wk
  have paid := signed_weight_at (sh p) (sh k) (sh y) (sh h) (sh J) (sh H) (sh R) (sh N) (sh a) (sh b) (sh A) j
    (Order.shift_one_le hy).wk (Order.shift_one_le hh).wk (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk
    (Order.shift_le ha).wk hb' live small (Order.shift_le hH).wk (Order.shift_one_le hHpos).wk hscale' hp' clock'
  simpa only [Δ,sh,j,Syn.shift,Q,F,S,L,U,C,D,T,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,
    subst_heightNumerator,subst_reportHeightDivisions,subst_meshDenominator,subst_leftNumerator,subst_weightRows,
    ceilingNumerator,subst_rootWeight,subst_unit,subst_weightDenominator] using paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftSignedKernelWeight
