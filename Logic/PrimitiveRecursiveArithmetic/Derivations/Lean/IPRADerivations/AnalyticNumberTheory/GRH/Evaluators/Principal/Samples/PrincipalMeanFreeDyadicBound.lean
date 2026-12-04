import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeShell
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalDyadicVariationBudget

/-! The actual mean-free raw prefix stays within the grouped dyadic
variation budget at a common weight and phase clock. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMeanFreeDyadicBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same distance_radius_scale)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalDyadicVariationBudget (weight pathRows path_bound subst_pathRows)
open PrincipalMeanFreePrefix (centeredHead subst_centeredHead)
open PrincipalMeanFreeShell (short_shell_distance_half_unit)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scale (V i : PTm n) : PTm n := V*unit i
def clipped (M V i : PTm n) : PTm n := monus M (monus M (scale V i))

ipra_subst scale
ipra_subst clipped

theorem scale_next (V i : PTm n) : Γ ⊢[PRAAx] scale V (succ i) ≐ scale V i+scale V i :=
  (congrMul (.eqRefl V) (pw_succ two i)).eqTrans (by unfold scale unit; ipra_ring)

theorem clipped_done (M V i : PTm n) (h : Γ ⊢[PRAAx] le M (scale V i)) :
    Γ ⊢[PRAAx] clipped M V i ≐ M :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)

theorem clipped_active (M V i : PTm n) (h : Γ ⊢[PRAAx] le (scale V i) M) :
    Γ ⊢[PRAAx] clipped M V i ≐ scale V i :=
  Common.monus_monus_of_le h

theorem clipped_upper (M V i : PTm n) : Γ ⊢[PRAAx] le (clipped M V i) (scale V i) := by
  refine (le_total M (scale V i)).orE ?_ ?_
  · exact le_congr (clipped_done M V i Prf.hyp0).eqSymm (.eqRefl _) Prf.hyp0
  · exact le_congr (clipped_active M V i Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)

private def state (M V q K p a b tpos tneg den i : PTm n) : PTm n :=
  centeredHead (q*clipped M V i) q K p a b tpos tneg den

ipra_subst state

private theorem state_congr (q K p a b tpos tneg den : PTm n) {U V : PTm n} (h : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] centeredHead U q K p a b tpos tneg den ≐ centeredHead V q K p a b tpos tneg den := by
  ipra_congr (centeredHead (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [h,.eqRefl q,.eqRefl K,.eqRefl p,.eqRefl a,.eqRefl b,.eqRefl tpos,.eqRefl tneg,.eqRefl den]

private theorem adjacent (M V q K p a b tpos tneg den R d J i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p))
    (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] distanceBounded (state M V q K p a b tpos tneg den (succ i))
      (state M V q K p a b tpos tneg den i) ((q*(num 3*R+num 5))*weight d J i) (two*unit J) := by
  let t := quo i d
  let B := scale V i
  let D := two*unit J
  let C := q*(num 3*R+num 5)
  let u := weight d J i
  let X := state M V q K p a b tpos tneg den (succ i)
  let Y := state M V q K p a b tpos tneg den i
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ Common.one_le_two (unit_positive _)
  have advance : Γ ⊢[PRAAx] le B (scale V (succ i)) :=
    le_congr (.eqRefl _) (scale_next V i).eqSymm (le_add_right _ _)
  refine (le_total M B).orE ?_ ?_
  · let Δ := le M B :: Γ
    have hM : Δ ⊢[PRAAx] le M B := Prf.hyp0
    have prev := state_congr q K p a b tpos tneg den (congrMul (.eqRefl q) (clipped_done M V i hM))
    have next := state_congr q K p a b tpos tneg den
      (congrMul (.eqRefl q) (clipped_done M V (succ i) (le_trans hM advance.wk)))
    exact distance_congr next.eqSymm prev.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hD.wk (zero_le (C*u))
        (distance_refl_zero (centeredHead (q*M) q K p a b tpos tneg den) D hD.wk))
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
    have raw := short_shell_distance_half_unit q (q*B) L K p a b tpos tneg den R d t
      hq.wk hb.wk hab.wk hd.wk hR.wk RV (le_trans (GaussianExponentialReference.unit_monotone ht') below)
      (mul_le_mul_left q lSmall) (le_trans (mul_le_mul_left q hM) hp.wk)
    have pref := state_congr q K p a b tpos tneg den (congrMul (.eqRefl q) (clipped_active M V i hM))
    have new : Δ ⊢[PRAAx] q*B+q*L ≐ q*clipped M V (succ i) :=
      (mul_add _ _ _).eqSymm.eqTrans (congrMul (.eqRefl _) bEq.eqSymm)
    have r := distance_congr (state_congr q K p a b tpos tneg den new) pref.eqSymm
      (.eqRefl _) (.eqRefl _) raw
    have hTJ : Δ ⊢[PRAAx] le t J :=
      le_trans (PrincipalDyadicVariationBudget.quotient_le d i hd'.wk) (le_of_lt hi.wk)
    have denominators : Δ ⊢[PRAAx] D ≐ (two*unit t)*u := by
      unfold D u weight
      exact (congrMul (.eqRefl _) ((congrAp2 powF (eq_add_of_le hTJ) (.eqRefl _)).eqTrans
        (pw_add two t (monus J t)))).eqTrans (mul_assoc _ _ _).eqSymm
    exact distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) denominators.eqSymm
      (distance_radius_scale (positive_product _ _ Common.one_le_two (unit_positive t))
        (unit_positive (monus J t)) r)

private def stateData (M V q K p a b tpos tneg den : PTm n) : PTm n :=
  pack ![M,V,q,K,p,a,b,tpos,tneg,den]

ipra_subst stateData [subst_pack]

private def stateBody : PTm 2 :=
  let f (i : Fin 10) := at1 (projections 10 i) (var 1 : PTm 2)
  state (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (var 0)

private theorem state_at (M V q K p a b tpos tneg den i : PTm n) :
    Γ ⊢[PRAAx] inst2 stateBody i (stateData M V q K p a b tpos tneg den) ≐ state M V q K p a b tpos tneg den i := by
  let xs : Fin 10 → PTm n := ![M,V,q,K,p,a,b,tpos,tneg,den]
  have f (j : Fin 10) : Γ ⊢[PRAAx] at1 (projections 10 j) (pack xs) ≐ xs j := projections_pack xs j
  simp only [stateBody, inst2, subst_state, at1_subst, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (state (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
    with [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,.eqRefl i] using [stateData,xs]

/-- The half-period Abel bound and the dyadic variation sum together
control the whole actual finite mean-free tail at the fixed clocks. -/
theorem aligned_tail_unit (M V q K p a b tpos tneg den R d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (centeredHead (q*M) q K p a b tpos tneg den)
      (centeredHead (q*V) q K p a b tpos tneg den) (d*(q*(num 3*R+num 5))) one := by
  let J := binaryLength M
  let z := stateData M V q K p a b tpos tneg den
  let C := q*(num 3*R+num 5)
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
    have step := adjacent (sh M) (sh V) (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
      (sh R) (sh d) (sh J) i (Order.shift_one_le hq).wk (Order.shift_one_le hV).wk (Order.shift_one_le hb).wk
      hab' (Order.shift_one_le hd).wk (Order.shift_one_le hd').wk hR' rs hp' (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh J))
    have at0 := state_at (Γ := Δ) (sh M) (sh V) (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) i
    have at1 := state_at (Γ := Δ) (sh M) (sh V) (sh q) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (succ i)
    simpa only [Δ,i,sh,Syn.shift,z,C,subst_stateData,PTm.subst_mul,PTm.subst_num,PTm.subst_add] using
      distance_congr at1.eqSymm at0.eqSymm (.eqRefl _) (.eqRefl _) step
  have startEq : Γ ⊢[PRAAx] scale V zero ≐ V :=
    (congrMul (.eqRefl _) (pw_zero two)).eqTrans (Common.mul_one_right _)
  have start := clipped_active M V zero (le_congr startEq.eqSymm (.eqRefl _) hVM)
  have endBound : Γ ⊢[PRAAx] le M (scale V J) :=
    le_trans (binary_length_correct M).andE₁
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit J) hV))
  have finish := clipped_done M V J endBound
  have e0 := (state_at (Γ := Γ) M V q K p a b tpos tneg den zero).eqTrans
    (state_congr q K p a b tpos tneg den (congrMul (.eqRefl _) (start.eqTrans startEq)))
  have e1 := (state_at (Γ := Γ) M V q K p a b tpos tneg den J).eqTrans
    (state_congr q K p a b tpos tneg den (congrMul (.eqRefl _) finish))
  exact distance_congr e1 e0 (.eqRefl _) (.eqRefl _) (path_bound _ _ _ _ _ hd' rows)

theorem aligned_tail (M V q K p a b tpos tneg den R d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V) (hVM : Γ ⊢[PRAAx] le V M)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hd' : Γ ⊢[PRAAx] le one d)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*V)) (hp : Γ ⊢[PRAAx] le (q*M) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (centeredHead (q*M) q K p a b tpos tneg den)
      (centeredHead (q*V) q K p a b tpos tneg den) (d*(q*(num 9*R+num 5))) one := by
  exact distance_radius_mono_same (le_refl one)
    (le_of_eq_add (d := num 6*d*q*R) (by ipra_ring))
    (aligned_tail_unit M V q K p a b tpos tneg den R d hq hV hVM hb hab hd hd' hR hRs hp)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalMeanFreeDyadicBound
