import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalRegularizedBandSchedule

/-! The actual unrestricted regularized principal prefix has a
uniform bound for any finite cutoff change after a small initial head. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleDyadicBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_radius_scale)
open GaussianRationalHorner (positive_product qadd subst_qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalDyadicVariationBudget (weight pathRows path_bound subst_pathRows)
open PrincipalMeanFreeDyadicBound (scale clipped scale_next clipped_done clipped_active clipped_upper)
open PrincipalMeanFreePrefix (baseRegularized regularizingFactor)
open PrincipalRegularizedBandSchedule (windowBudget subst_windowBudget sharp_shell subst_coordinate subst_rawClock)
open PrincipalZetaBoundaryBand (subst_baseRegularized subst_regularizingFactor)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterWeightedPhaseAgreement (coordinate)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def state (M V K p a b tpos tneg den A z i : PTm n) : PTm n :=
  baseRegularized (clipped M V i) K p a b tpos tneg den A z

ipra_subst state [PrincipalMeanFreeDyadicBound.subst_clipped]

private theorem cutoff_eq (K p a b tpos tneg den A z : PTm n) {U V : PTm n} (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] baseRegularized U K p a b tpos tneg den A z ≐ baseRegularized V K p a b tpos tneg den A z := by
  ipra_congr (baseRegularized (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    (var 7) (var 8) (var 9) : PTm 10) with [h,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,
      .eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]

private theorem clipped_le (M V i : PTm n) : Γ ⊢[PRAAx] le (clipped M V i) M :=
  Common.monus_le_self _ _

private theorem step (M V K p a b tpos tneg den A z B d J i : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le (num 10*B) V)
    (hB0 : Γ ⊢[PRAAx] le (num 8) B) (hD : Γ ⊢[PRAAx] le one d)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tpos tneg den)
    (hden : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) (hp0 : Γ ⊢[PRAAx] le (num 3) p)
    (hp : Γ ⊢[PRAAx] le (num 4*windowBudget one M a b tpos tneg den B J) (unit p))
    (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] distanceBounded (state M V K p a b tpos tneg den A z (succ i))
      (state M V K p a b tpos tneg den A z i)
      ((num 5*(B*B)+one)*weight d J i) (two*unit J) := by
  let t := quo i d
  let H := scale V i
  let D := two*unit J
  let E := num 5*(B*B)+one
  let u := weight d J i
  have hDen : Γ ⊢[PRAAx] le one D := positive_product _ _ Common.one_le_two (unit_positive _)
  have advance : Γ ⊢[PRAAx] le H (scale V (succ i)) :=
    le_congr (.eqRefl _) (scale_next V i).eqSymm (le_add_right _ _)
  refine (le_total M H).orE ?_ ?_
  · let Δ := le M H :: Γ
    have hM : Δ ⊢[PRAAx] le M H := Prf.hyp0
    have prev := cutoff_eq K p a b tpos tneg den A z (clipped_done M V i hM)
    have next := cutoff_eq K p a b tpos tneg den A z (clipped_done M V (succ i) (le_trans hM advance.wk))
    exact distance_congr next.eqSymm prev.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hDen.wk (zero_le (E*u))
        (distance_refl_zero (baseRegularized M K p a b tpos tneg den A z) D hDen.wk))
  · let Δ := le H M :: Γ
    let L := monus (clipped M V (succ i)) H
    have hM : Δ ⊢[PRAAx] le H M := Prf.hyp0
    have bh : Δ ⊢[PRAAx] le H (clipped M V (succ i)) := by
      refine (le_total M (scale V (succ i))).orE ?_ ?_
      · exact le_congr (.eqRefl _) (clipped_done M V (succ i) Prf.hyp0).eqSymm hM.wk
      · exact le_congr (.eqRefl _) (clipped_active M V (succ i) Prf.hyp0).eqSymm advance.wk.wk
    have bEq : Δ ⊢[PRAAx] clipped M V (succ i) ≐ H+L := eq_add_of_le bh
    have small : Δ ⊢[PRAAx] le (H+L) (H+H) :=
      le_congr bEq (scale_next V i) (clipped_upper M V (succ i))
    have lSmall : Δ ⊢[PRAAx] le L H := le_of_add_le_add_right (le_congr (add_comm _ _) (.eqRefl _) small)
    have endLe : Δ ⊢[PRAAx] le (H+L) M := le_congr bEq (.eqRefl _) (clipped_le M V (succ i))
    have ht' : Δ ⊢[PRAAx] le (d*t) i :=
      le_congr (.eqRefl _) (div_mod_at (x := i) (Common.pos_of_one_le hD.wk)).andE₁.eqSymm (le_add_right _ _)
    have below : Δ ⊢[PRAAx] le (unit i) H :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit i) hV.wk)
    have VH : Δ ⊢[PRAAx] le V H :=
      le_congr (Common.mul_one_right V) (.eqRefl _) (mul_le_mul_left V (unit_positive i))
    have hTJ : Δ ⊢[PRAAx] le t J :=
      le_trans (PrincipalDyadicVariationBudget.quotient_le d i hD.wk) (le_of_lt hi.wk)
    have raw := sharp_shell H L M K p a b tpos tneg den A z B d t J
      (le_trans (GaussianExponentialReference.unit_monotone ht') below) (le_trans hB.wk VH) hB0.wk lSmall endLe hTJ
      hs.wk hz.wk hden.wk hb.wk hab.wk hK.wk hp0.wk hp.wk
    have prev := cutoff_eq K p a b tpos tneg den A z (clipped_active M V i hM)
    have next := cutoff_eq K p a b tpos tneg den A z bEq
    have r := distance_congr next.eqSymm prev.eqSymm (.eqRefl _) (.eqRefl _) raw
    have denominators : Δ ⊢[PRAAx] D ≐ (two*unit t)*u := by
      unfold D u weight
      exact (congrMul (.eqRefl _) ((congrAp2 powF (eq_add_of_le hTJ) (.eqRefl _)).eqTrans
        (pw_add two t (monus J t)))).eqTrans (mul_assoc _ _ _).eqSymm
    exact distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) denominators.eqSymm
      (distance_radius_scale (positive_product _ _ Common.one_le_two (unit_positive t))
        (unit_positive (monus J t)) r)

private def stateData (M V K p a b tpos tneg den A z : PTm n) : PTm n :=
  pack ![M,V,K,p,a,b,tpos,tneg,den,A,z]

ipra_subst stateData [subst_pack]

private def stateBody : PTm 2 :=
  let f (i : Fin 11) := at1 (projections 11 i) (var 1 : PTm 2)
  state (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (var 0)

private theorem state_at (M V K p a b tpos tneg den A z i : PTm n) :
    Γ ⊢[PRAAx] inst2 stateBody i (stateData M V K p a b tpos tneg den A z) ≐ state M V K p a b tpos tneg den A z i := by
  let xs : Fin 11 → PTm n := ![M,V,K,p,a,b,tpos,tneg,den,A,z]
  have f (j : Fin 11) : Γ ⊢[PRAAx] at1 (projections 11 j) (pack xs) ≐ xs j := projections_pack xs j
  simp only [stateBody, inst2, subst_state, at1_subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (state (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
    (var 9) (var 10) (var 11) : PTm 12) with [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,.eqRefl i] using [stateData,xs]

/-- The bound is uniform even when the literal cutoff is much larger
than its initial head and the real part is as small as (1/d). -/
theorem finite_tail (M V K p a b tpos tneg den A z B d : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M) (hB : Γ ⊢[PRAAx] le (num 10*B) V)
    (hB0 : Γ ⊢[PRAAx] le (num 8) B) (hD : Γ ⊢[PRAAx] le one d)
    (hs : Γ ⊢[PRAAx] bounded (coordinate a b tpos tneg den) B one)
    (hz : Γ ⊢[PRAAx] qadd (regularizingFactor A z) qone ≐ coordinate a b tpos tneg den)
    (hden : Γ ⊢[PRAAx] le one den) (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a))
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) (hp0 : Γ ⊢[PRAAx] le (num 3) p)
    (hp : Γ ⊢[PRAAx] le (num 4*windowBudget one M a b tpos tneg den B (binaryLength M)) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (baseRegularized M K p a b tpos tneg den A z)
      (baseRegularized V K p a b tpos tneg den A z) (d*(num 5*(B*B)+one)) one := by
  let J := binaryLength M
  let x := stateData M V K p a b tpos tneg den A z
  let C := num 5*(B*B)+one
  have rows : Γ ⊢[PRAAx] pathRows stateBody x d J C := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh J) :: Γ.map Fm.shift
    have hB' : Δ ⊢[PRAAx] le (num 10*sh B) (sh V) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_num] using hB.shift.wk
    have hB0' : Δ ⊢[PRAAx] le (num 8) (sh B) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hB0.shift.wk
    have hs' : Δ ⊢[PRAAx] bounded (coordinate (sh a) (sh b) (sh tpos) (sh tneg) (sh den)) (sh B) one := by
      simpa [Δ,sh,Fm.shift,Syn.shift,subst_coordinate] using hs.shift.wk
    have hz' : Δ ⊢[PRAAx] qadd (regularizingFactor (sh A) (sh z)) qone ≐ coordinate (sh a) (sh b) (sh tpos) (sh tneg) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_qadd,subst_regularizingFactor,
        subst_qone,subst_coordinate] using hz.shift.wk
    have hab' : Δ ⊢[PRAAx] le (sh b) (sh d*sh a) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hab.shift.wk
    have hK' : Δ ⊢[PRAAx] le (rawClock (sh p) (sh b)) (sh K) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_rawClock] using hK.shift.wk
    have hp0' : Δ ⊢[PRAAx] le (num 3) (sh p) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hp0.shift.wk
    have hp' : Δ ⊢[PRAAx] le (num 4*windowBudget one (sh M) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh B) (sh J))
        (unit (sh p)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,J,subst_le,subst_windowBudget,subst_unit,PTm.subst_mul,
        PTm.subst_num,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hp.shift.wk
    have next := step (sh M) (sh V) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh A)
      (sh z) (sh B) (sh d) (sh J) i (Order.shift_one_le hV).wk hB' hB0' (Order.shift_one_le hD).wk hs' hz'
      (Order.shift_one_le hden).wk (Order.shift_one_le hb).wk hab' hK' hp0' hp' (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh J))
    have u := state_at (Γ := Δ) (sh M) (sh V) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
      (sh A) (sh z) i
    have v := state_at (Γ := Δ) (sh M) (sh V) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
      (sh A) (sh z) (succ i)
    simpa only [Δ,i,sh,Syn.shift,x,C,subst_stateData,PTm.subst_mul,PTm.subst_num,PTm.subst_add,one,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using distance_congr v.eqSymm u.eqSymm (.eqRefl _) (.eqRefl _) next
  have startEq : Γ ⊢[PRAAx] scale V zero ≐ V :=
    (congrMul (.eqRefl _) (pw_zero two)).eqTrans (Common.mul_one_right _)
  have start := clipped_active M V zero (le_congr startEq.eqSymm (.eqRefl _) hVM)
  have endBound : Γ ⊢[PRAAx] le M (scale V J) :=
    le_trans (binary_length_correct M).andE₁
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit J) hV))
  have finish := clipped_done M V J endBound
  have e0 := (state_at (Γ := Γ) M V K p a b tpos tneg den A z zero).eqTrans
    (cutoff_eq K p a b tpos tneg den A z (start.eqTrans startEq))
  have e1 := (state_at (Γ := Γ) M V K p a b tpos tneg den A z J).eqTrans
    (cutoff_eq K p a b tpos tneg den A z finish)
  exact distance_congr e1 e0 (.eqRefl _) (.eqRefl _) (path_bound _ _ _ _ _ hD rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleDyadicBound
