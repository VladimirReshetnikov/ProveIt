import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerLine

/-! A uniform finite tail for the literal prime-power samples on the right line. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerEulerTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr subst_sum)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open ComplexQuarticDyadicTail (dyadic dyadic_succ subst_dyadic dyadic_monotone
  geometricPathRows geometric_path_bound)
open RetainedPrimePowerEulerLine (source subst_source data subst_data body prefixSample dyadic_interval_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def clipped (M t : PTm n) : PTm n := monus M (monus M (dyadic t))

ipra_subst clipped

private theorem clipped_done (M t : PTm n) (h : Γ ⊢[PRAAx] le M (dyadic t)) :
    Γ ⊢[PRAAx] clipped M t ≐ M :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)

private theorem clipped_active (M t : PTm n) (h : Γ ⊢[PRAAx] le (dyadic t) M) :
    Γ ⊢[PRAAx] clipped M t ≐ dyadic t := Common.monus_monus_of_le h

private theorem clipped_upper (M t : PTm n) : Γ ⊢[PRAAx] le (clipped M t) (dyadic t) :=
  .orE (le_total M (dyadic t))
    (le_congr (clipped_done M t Prf.hyp0).eqSymm (.eqRefl _) Prf.hyp0)
    (le_congr (clipped_active M t Prf.hyp0).eqSymm (.eqRefl _) (le_refl _))

private theorem clipped_step (M t q ordinal c l K p tpos tneg D : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p D) :
    Γ ⊢[PRAAx] distanceBounded (prefixSample (clipped M (succ t)) q ordinal c l K p tpos tneg D)
      (prefixSample (clipped M t) q ordinal c l K p tpos tneg D) (num 7) (unit t) := by
  let x := data q ordinal c l K p tpos tneg D
  let A := dyadic t
  let B := clipped M (succ t)
  let L := monus B A
  have advance := dyadic_monotone (Γ := Γ) (le_succ_self t)
  have hu := unit_positive (Γ := Γ) t
  refine .orE (le_total M A) ?_ ?_
  · let Δ := le M A :: Γ
    have done : Δ ⊢[PRAAx] le M A := Prf.hyp0
    have first := sum_index_congr body (clipped_done M t done) (.eqRefl x)
    have last := sum_index_congr body (clipped_done M (succ t) (le_trans done advance.wk)) (.eqRefl x)
    exact distance_congr last.eqSymm first.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hu.wk (zero_le _) (distance_refl_zero (sum body M x) (unit t) hu.wk))
  · let Δ := le A M :: Γ
    have live : Δ ⊢[PRAAx] le A M := Prf.hyp0
    have lower : Δ ⊢[PRAAx] le A B := by
      refine .orE (le_total M (dyadic (succ t))) ?_ ?_
      · exact le_congr (.eqRefl _) (clipped_done M (succ t) Prf.hyp0).eqSymm live.wk
      · exact le_congr (.eqRefl _) (clipped_active M (succ t) Prf.hyp0).eqSymm advance.wk.wk
    have cut := eq_add_of_le lower
    have room := le_congr cut (dyadic_succ t) (clipped_upper (Γ := Δ) M (succ t))
    have hL : Δ ⊢[PRAAx] le L (num 3*A) :=
      le_of_add_le_add_right (le_congr (add_comm _ _) (add_comm _ _) room)
    have split := (sum_index_congr body cut (.eqRefl x)).eqTrans
      (GaussianRationalMatrixFiniteSums.sum_split body A L x)
    have first := sum_index_congr body (clipped_active M t live) (.eqRefl x)
    have exactDifference := (qsub_congr split first).eqTrans
      (qadd_sub_cancel _ _ (sum_canonical (offB body) L (pairT A x)))
    exact bound_congr exactDifference.eqSymm (.eqRefl _) (.eqRefl _)
      (dyadic_interval_bound t L q ordinal c l K p tpos tneg D hs.wk hL)

private def pathBody : PTm 2 :=
  sum body (clipped (fstT (var 1)) (var 0)) (sndT (var 1))

private theorem path_at (M t x : PTm n) :
    Γ ⊢[PRAAx] inst2 pathBody t (pairT M x) ≐ sum body (clipped M t) x := by
  simp only [inst2,pathBody,subst_sum,subst_clipped,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply sum_index_congr body _ (snd_pair M x)
  ipra_congr (clipped (var 0) (var 1) : PTm 2) with [fst_pair M x,.eqRefl _]

/-- The prescribed dyadic tail applies to every future finite cutoff
and all ordinates of the original right vertical line. -/
theorem finite_tail (M t q ordinal c l K p tpos tneg D : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p D) (hStart : Γ ⊢[PRAAx] le (dyadic t) M) :
    Γ ⊢[PRAAx] distanceBounded (prefixSample M q ordinal c l K p tpos tneg D)
      (prefixSample (dyadic t) q ordinal c l K p tpos tneg D) (num 14) (unit t) := by
  let x := data q ordinal c l K p tpos tneg D
  let S := GaussianRootSchedule.binaryLength M
  have hEnd : Γ ⊢[PRAAx] le M (dyadic (t+S)) :=
    le_trans (GaussianRootSchedule.binary_length_correct M).andE₁
      (GaussianExponentialReference.unit_monotone
        (le_trans (le_add_left S t) (le_congr (one_mul _)
          (.eqRefl _) (mul_le_mul_right (t+S) Common.one_le_two))))
  have rows : Γ ⊢[PRAAx] geometricPathRows pathBody (pairT M x) t S (num 7) := by
    refine .allI (.impI ?_)
    simp only [x,Syn.shift,subst_pairT,subst_data,LeanProofs.IPRA.PTm.subst_num]
    let sh (X : PTm n) := Syn.shift X
    let Δ := Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let x' := data (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh D)
    have src : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh c) (sh p) (sh D) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using hs.shift
    let Δ' := lt i (sh S) :: Δ
    have step := clipped_step (sh M) (sh t+i) (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p)
      (sh tpos) (sh tneg) (sh D) (show Δ' ⊢[PRAAx] _ from src.wk)
    have nextIndex : Δ' ⊢[PRAAx] clipped (sh M) (sh t+succ i) ≐ clipped (sh M) (succ (sh t+i)) := by
      ipra_congr (clipped (var 0) (var 1) : PTm 2) with [.eqRefl _,add_succ (sh t) i]
    have next := (path_at (sh M) (sh t+succ i) x').eqTrans
      (sum_index_congr body nextIndex (.eqRefl x'))
    exact distance_congr next.eqSymm (path_at (sh M) (sh t+i) x').eqSymm (.eqRefl _) (.eqRefl _) step
  have shellSum := geometric_path_bound pathBody (pairT M x) t S (num 7) rows
  have first := (path_at M t x).eqTrans (sum_index_congr body (clipped_active M t hStart) (.eqRefl x))
  have last := (path_at M (t+S) x).eqTrans (sum_index_congr body (clipped_done M (t+S) hEnd) (.eqRefl x))
  have full := distance_congr last first (.eqRefl _) (.eqRefl _) shellSum
  have predLe : Γ ⊢[PRAAx] le (pred (unit S)) (unit S) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive S)).eqSymm (le_succ_self _)
  have pay : Γ ⊢[PRAAx] le (two*num 7*pred (unit S)*unit t) (num 14*unit (t+S)) :=
    le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] num 14*unit t*unit S ≐ num 14*(unit t*unit S)).eqTrans
        (congrMul (.eqRefl _) (pw_add two t S).eqSymm))
      (mul_le_mul_left (num 14*unit t) predLe)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (t+S)) (unit_positive t) pay full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerEulerTail
