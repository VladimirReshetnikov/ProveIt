import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeDyadicBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalShortShell

/-! # Finite dyadic summation for the original nonprincipal evaluator -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalDyadicBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CorrectedCharacterWeightedTail (body data finiteValue subst_data)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_radius_scale)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (block count subst_block subst_count)
open PrincipalDyadicVariationBudget (weight pathRows path_bound)
open PrincipalMeanFreeDyadicBound (scale clipped scale_next clipped_done clipped_active clipped_upper subst_clipped)
open RetainedCharacterDyadicCycle (cycleSamplePrecision subst_cycleSamplePrecision)
open RetainedNonprincipalShortShell (corrected_short_shell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def correctedData (q ordinal u K p a b tpos tneg den : PTm n) : PTm n :=
  let A := entry (block q) ordinal
  data (sndT A) q (fstT A) (cycleSamplePrecision q u) K p a b tpos tneg den

ipra_subst correctedData [subst_data,subst_entry,subst_block,subst_cycleSamplePrecision]

private def state (M V q x i : PTm n) : PTm n :=
  sum body (q*clipped M V i) x

ipra_subst state [subst_sum]

private def stateData (M V q x : PTm n) : PTm n :=
  pairT M (pairT V (pairT q x))

ipra_subst stateData

private theorem state_congr (x : PTm n) {U V : PTm n} (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] sum body U x ≐ sum body V x :=
  sum_index_congr body h (.eqRefl x)

private theorem adjacent (M V q ordinal u K p a b tpos tneg den R d J i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u) (hV : Γ ⊢[PRAAx] le one V)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p))
    (hi : Γ ⊢[PRAAx] lt i J) :
    let x := correctedData q ordinal u K p a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (state M V q x (succ i))
      (state M V q x i) ((two*q*(num 3*R+num 5))*weight d J i) (two*unit J) := by
  intro x
  let t := quo i d
  let B := scale V i
  let D := two*unit J
  let C := two*q*(num 3*R+num 5)
  let stepWeight := weight d J i
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ Common.one_le_two (unit_positive _)
  have advance : Γ ⊢[PRAAx] le B (scale V (succ i)) :=
    le_congr (.eqRefl _) (scale_next V i).eqSymm (le_add_right _ _)
  refine (le_total M B).orE ?_ ?_
  · let Δ := le M B :: Γ
    have hM : Δ ⊢[PRAAx] le M B := Prf.hyp0
    have prev := state_congr x (congrMul (.eqRefl q) (clipped_done M V i hM))
    have next := state_congr x
      (congrMul (.eqRefl q) (clipped_done M V (succ i) (le_trans hM advance.wk)))
    exact distance_congr next.eqSymm prev.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hD.wk (zero_le (C*stepWeight))
        (distance_refl_zero (sum body (q*M) x) D hD.wk))
  · let Δ := le B M :: Γ
    let L := monus (clipped M V (succ i)) B
    have hM : Δ ⊢[PRAAx] le B M := Prf.hyp0
    have bh : Δ ⊢[PRAAx] le B (clipped M V (succ i)) := by
      refine (le_total M (scale V (succ i))).orE ?_ ?_
      · exact le_congr (.eqRefl _) (clipped_done M V (succ i) Prf.hyp0).eqSymm hM.wk
      · exact le_congr (.eqRefl _) (clipped_active M V (succ i) Prf.hyp0).eqSymm advance.wk.wk
    have bEq : Δ ⊢[PRAAx] clipped M V (succ i) ≐ B+L := eq_add_of_le bh
    have small : Δ ⊢[PRAAx] le (B+L) (B+B) :=
      le_congr bEq (scale_next V i) (clipped_upper M V (succ i))
    have lSmall : Δ ⊢[PRAAx] le L B := le_of_add_le_add_right (le_congr (add_comm _ _) (.eqRefl _) small)
    have ht' : Δ ⊢[PRAAx] le (d*t) i :=
      le_congr (.eqRefl _) (div_mod_at (x := i) (Common.pos_of_one_le hd'.wk)).andE₁.eqSymm (le_add_right _ _)
    have below : Δ ⊢[PRAAx] le (unit i) (q*B) := by
      have h1 : Δ ⊢[PRAAx] le one (q*V) := Common.one_le_mul q V hq.wk hV.wk
      exact le_congr (one_mul _) (by unfold B scale; ipra_ring) (mul_le_mul_right (unit i) h1)
    have RV : Δ ⊢[PRAAx] le R (q*B) :=
      le_trans hRs.wk (le_congr (Common.mul_one_right _) (by unfold B scale; ipra_ring)
        (mul_le_mul_left (q*V) (unit_positive i)))
    have shell := corrected_short_shell (q*B) L q ordinal u K p a b tpos tneg den R d t
      hq.wk ho.wk hu.wk hb.wk hab.wk hd.wk hR.wk RV
      (le_trans (GaussianExponentialReference.unit_monotone ht') below)
      (mul_le_mul_left q lSmall) (le_trans (mul_le_mul_left q hM) hp.wk)
    have half : Δ ⊢[PRAAx] le (two*quo q two) q := Division.mul_quo_le (.eqRefl two)
    have cap : Δ ⊢[PRAAx] le (num 66*quo q two) (num 64*q) := by
      ipra_le 33*sl half + 31*sl (zero_le q)
    have raw : Δ ⊢[PRAAx] distanceBounded (sum body (q*B+q*L) x)
        (sum body (q*B) x) C (two*unit t) := by
      refine distance_radius_mono _ _ _ _ _ _
        (positive_product _ _ (Common.one_le_succ (num 31)) (unit_positive t))
        (positive_product _ _ Common.one_le_two (unit_positive t)) ?_ shell
      exact le_congr (by ipra_ring) (by dsimp only [C]; ipra_ring)
        (mul_le_mul_right ((num 3*R+num 5)*unit t) cap)
    have pref := state_congr x (congrMul (.eqRefl q) (clipped_active M V i hM))
    have new : Δ ⊢[PRAAx] q*B+q*L ≐ q*clipped M V (succ i) :=
      (mul_add _ _ _).eqSymm.eqTrans (congrMul (.eqRefl _) bEq.eqSymm)
    have r := distance_congr (state_congr x new) pref.eqSymm
      (.eqRefl _) (.eqRefl _) raw
    have hTJ : Δ ⊢[PRAAx] le t J :=
      le_trans (PrincipalDyadicVariationBudget.quotient_le d i hd'.wk) (le_of_lt hi.wk)
    have denominators : Δ ⊢[PRAAx] D ≐ (two*unit t)*stepWeight := by
      unfold D stepWeight weight
      exact (congrMul (.eqRefl _) ((congrAp2 powF (eq_add_of_le hTJ) (.eqRefl _)).eqTrans
        (pw_add two t (monus J t)))).eqTrans (mul_assoc _ _ _).eqSymm
    exact distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) denominators.eqSymm
      (distance_radius_scale (positive_product _ _ Common.one_le_two (unit_positive t))
        (unit_positive (monus J t)) r)

private def stateBody : PTm 2 :=
  state (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))) (var 0)

private theorem state_at (M V q x i : PTm n) :
    Γ ⊢[PRAAx] inst2 stateBody i (stateData M V q x) ≐ state M V q x i := by
  simp only [stateBody, inst2, subst_state, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let A := pairT q x
  let B := pairT V A
  have tail : Γ ⊢[PRAAx] sndT (stateData M V q x) ≐ B := snd_pair _ _
  have next := tail.sndE
  have head : Γ ⊢[PRAAx] fstT (stateData M V q x) ≐ M := fst_pair _ _
  ipra_congr (state (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [head,tail.fstE,next.fstE,next.sndE,.eqRefl i]

/-- Sum the original corrected nonprincipal short shells on the clipped
doubling path between the two aligned finite cutoffs. -/
theorem corrected_tail_bound (M V q ordinal u K p a b tpos tneg den R d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u) (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p)) :
    let A := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    Γ ⊢[PRAAx] distanceBounded
      (finiteValue (q*M) (sndT A) q (fstT A) c K p a b tpos tneg den)
      (finiteValue (q*V) (sndT A) q (fstT A) c K p a b tpos tneg den)
      (d*(two*q*(num 3*R+num 5))) one := by
  intro A c
  let x := correctedData q ordinal u K p a b tpos tneg den
  let J := binaryLength M
  let z := stateData M V q x
  let C := two*q*(num 3*R+num 5)
  have rows : Γ ⊢[PRAAx] pathRows stateBody z d J C := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh J) :: Γ.map Fm.shift
    have hR' : Δ ⊢[PRAAx] bounded (ComplexPhase.coefficient (sh tpos) (sh tneg) (sh den)) (sh R) one := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hR.shift.wk
    have rs : Δ ⊢[PRAAx] le (sh R) (sh q*sh V) := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hRs.shift.wk
    have hab' : Δ ⊢[PRAAx] le (sh b) (sh d*sh a) := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hab.shift.wk
    have hp' : Δ ⊢[PRAAx] le (sh q*sh M) (unit (sh p)) := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hp.shift.wk
    have ho' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
    have hu' : Δ ⊢[PRAAx] le (num 26) (sh u) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hu.shift.wk
    have step := adjacent (sh M) (sh V) (sh q) (sh ordinal) (sh u) (sh K) (sh p) (sh a) (sh b)
      (sh tpos) (sh tneg) (sh den)
      (sh R) (sh d) (sh J) i (Order.shift_one_le hq).wk ho' hu' (Order.shift_one_le hV).wk (Order.shift_one_le hb).wk
      hab' (Order.shift_one_le hd).wk (Order.shift_one_le hd').wk hR' rs hp' (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh J))
    let x' := correctedData (sh q) (sh ordinal) (sh u) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
    have at0 := state_at (Γ := Δ) (sh M) (sh V) (sh q) x' i
    have at1 := state_at (Γ := Δ) (sh M) (sh V) (sh q) x' (succ i)
    simpa only [Δ,i,sh,Syn.shift,z,C,x,x',subst_stateData,subst_correctedData,PTm.subst_mul,PTm.subst_num,
      PTm.subst_add,PTm.subst_succ,PTm.subst_zero,two,one] using
      distance_congr at1.eqSymm at0.eqSymm (.eqRefl _) (.eqRefl _) step
  have startEq : Γ ⊢[PRAAx] scale V zero ≐ V :=
    (congrMul (.eqRefl _) (pw_zero two)).eqTrans (Common.mul_one_right _)
  have start := clipped_active M V zero (le_congr startEq.eqSymm (.eqRefl _) hVM)
  have endBound : Γ ⊢[PRAAx] le M (scale V J) :=
    le_trans (binary_length_correct M).andE₁
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit J) hV))
  have finish := clipped_done M V J endBound
  have e0 := (state_at (Γ := Γ) M V q x zero).eqTrans
    (state_congr x (congrMul (.eqRefl _) (start.eqTrans startEq)))
  have e1 := (state_at (Γ := Γ) M V q x J).eqTrans
    (state_congr x (congrMul (.eqRefl _) finish))
  exact distance_congr e1 e0 (.eqRefl _) (.eqRefl _) (path_bound _ _ _ _ _ hd' rows)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalDyadicBound
