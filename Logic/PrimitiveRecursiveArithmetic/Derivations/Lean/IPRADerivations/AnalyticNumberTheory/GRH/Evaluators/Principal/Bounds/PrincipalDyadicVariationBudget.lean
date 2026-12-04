import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticDyadicTail

/-! Exact finite dyadic budget for a sequence of doubling intervals
whose decay exponent increases after groups of d intervals. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalDyadicVariationBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight (d J i : PTm n) : PTm n := unit (monus J (quo i d))
def remaining (d J i : PTm n) : PTm n := monus (two*d) (rem i d)*weight d J i

ipra_subst weight
ipra_subst remaining

theorem quotient_le (d i : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] le (quo i d) i := by
  have r := (div_mod_at (x := i) (Common.pos_of_one_le hd)).andE₁
  exact le_trans
    (le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right (quo i d) hd))
    (le_congr (.eqRefl _) r.eqSymm (le_add_right _ _))

theorem remaining_zero (d J : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] remaining d J zero ≐ two*d*unit J := by
  have r := div_mod_unique_at (x := zero) (d := d) (q := zero) (r := zero) (Common.pos_of_one_le hd)
    (by ipra_ring) hd
  have ew : Γ ⊢[PRAAx] weight d J zero ≐ unit J := by
    exact congrAp2 powF ((congrMonus (.eqRefl _) r.andE₁).eqTrans (monus_zero _)) (.eqRefl _)
  exact congrMul ((congrMonus (.eqRefl _) r.andE₂).eqTrans (monus_zero _)) ew

private theorem weight_congr (d J : PTm n) {i j : PTm n}
    (h : Γ ⊢[PRAAx] quo i d ≐ quo j d) : Γ ⊢[PRAAx] weight d J i ≐ weight d J j :=
  congrAp2 powF (congrMonus (.eqRefl _) h) (.eqRefl _)

private theorem coefficient_room (d i : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (rem i d) (two*d) :=
  lt_of_lt_of_le (div_mod_at (x := i) (Common.pos_of_one_le hd)).andE₂
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two))

theorem remaining_step (d J i : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] remaining d J i ≐ remaining d J (succ i)+weight d J i := by
  let r := rem i d
  let k := quo i d
  let u := weight d J i
  let v := weight d J (succ i)
  let A := monus (two*d) r
  have hcase := (div_mod_at (x := i) (Common.pos_of_one_le hd))
  have start : Γ ⊢[PRAAx] succ i ≐ d*k+succ r :=
    (congrSucc hcase.andE₁).eqTrans (add_succ _ _).eqSymm
  have heq := Common.monus_succ_of_lt (coefficient_room d i hd)
  refine (lt_or_le (succ r) d).orE ?_ ?_
  · let Δ := lt (succ r) d :: Γ
    have next := div_mod_unique_at (Γ := Δ) (Common.pos_of_one_le hd.wk) start.wk Prf.hyp0
    have wNext : Δ ⊢[PRAAx] v ≐ u := weight_congr d J next.andE₁
    have cNext : Δ ⊢[PRAAx] monus (two*d) (rem (succ i) d) ≐ monus (two*d) (succ r) :=
      congrMonus (.eqRefl _) next.andE₂
    exact (congrMul heq.wk (.eqRefl u)).eqTrans
      ((succ_mul _ _).eqTrans (congrAdd (congrMul cNext.eqSymm wNext.eqSymm) (.eqRefl u)))
  · let Δ := le d (succ r) :: Γ
    have finish : Δ ⊢[PRAAx] succ r ≐ d := le_antisymm hcase.andE₂.wk Prf.hyp0
    have index : Δ ⊢[PRAAx] succ i ≐ d*(succ k)+zero :=
      (start.wk.eqTrans (congrAdd (.eqRefl _) finish)).eqTrans
        ((mul_succ d k).eqSymm.eqTrans (add_zero _).eqSymm)
    have next := div_mod_unique_at (Γ := Δ) (Common.pos_of_one_le hd.wk) index hd.wk
    have cNext : Δ ⊢[PRAAx] monus (two*d) (rem (succ i) d) ≐ two*d :=
      (congrMonus (.eqRefl _) next.andE₂).eqTrans (monus_zero _)
    have cHere : Δ ⊢[PRAAx] A ≐ succ d := heq.wk.eqTrans
      (congrSucc ((congrMonus (.eqRefl _) finish).eqTrans
        ((congrMonus (by ipra_ring : Δ ⊢[PRAAx] two*d ≐ d+d) (.eqRefl _)).eqTrans (add_monus _ _))))
    have hk : Δ ⊢[PRAAx] lt k J := lt_of_le_of_lt (quotient_le d i hd).wk hi.wk
    have vv : Δ ⊢[PRAAx] v ≐ unit (monus J (succ k)) := congrAp2 powF (congrMonus (.eqRefl _) next.andE₁) (.eqRefl _)
    have uu : Δ ⊢[PRAAx] u ≐ two*v :=
      (congrAp2 powF (Common.monus_succ_of_lt hk) (.eqRefl _)).eqTrans
        ((pw_succ two _).eqTrans ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) vv.eqSymm)))
    exact (congrMul cHere uu).eqTrans
      ((by ipra_ring : Δ ⊢[PRAAx] succ d*(two*v) ≐ two*d*v+two*v).eqTrans
        (congrAdd (congrMul cNext.eqSymm (.eqRefl _)) uu.eqSymm))

def pathRows (f : PTm 2) (x d J C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift J) ⟶
    distanceBounded (inst2 f (succ (var 0)) (Syn.shift x)) (inst2 f (var 0) (Syn.shift x))
      (Syn.shift C*weight (Syn.shift d) (Syn.shift J) (var 0)) (two*unit (Syn.shift J)))

ipra_subst pathRows [Syn.subst_shift, Syn.shift_subst]

private def pathLaw (f : PTm 2) (x d J C i : PTm n) : Fm PTm n :=
  le (remaining d J i) (remaining d J zero) ⋏
    distanceBounded (inst2 f i x) (inst2 f zero x)
      (C*monus (remaining d J zero) (remaining d J i)) (two*unit J)

ipra_subst pathLaw

private theorem path_step (f : PTm 2) (x d J C i : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] lt i J)
    (hlaw : Γ ⊢[PRAAx] pathLaw f x d J C i) (hrows : Γ ⊢[PRAAx] pathRows f x d J C) :
    Γ ⊢[PRAAx] pathLaw f x d J C (succ i) := by
  let R := remaining d J zero
  let A := remaining d J i
  let B := remaining d J (succ i)
  let U := weight d J i
  have step := remaining_step d J i hd hi
  have cur : Γ ⊢[PRAAx] le A R := hlaw.andE₁
  have next : Γ ⊢[PRAAx] le B R := le_trans (le_congr (.eqRefl _) step.eqSymm (le_add_right _ _)) cur
  have row : Γ ⊢[PRAAx] lt i J ⟶ distanceBounded (inst2 f (succ i) x) (inst2 f i x) (C*U) (two*unit J) := by
    simpa only [pathRows, U, Fm.subst_imp, subst_lt, subst_distanceBounded, subst_inst2,
      subst_weight, subst_unit, PTm.subst_mul, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hrows.allE i
  have hn : Γ ⊢[PRAAx] C*U+C*monus R A ≐ C*monus R B := by
    have es := natEq step
    have ea := natEq (eq_add_of_le cur)
    have eb := natEq (eq_add_of_le next)
    apply deriveNat
    ipra_simps
    linear_combination Groth.ι (IPRA.Q.mk Γ C)*(eb-ea-es)
  have sum := distance_triangle_same _ _ _ _ _ _ (positive_product _ _ Common.one_le_two (unit_positive J))
    (row.impE hi) hlaw.andE₂
  exact .andI next (distance_congr (.eqRefl _) (.eqRefl _) hn (.eqRefl _) sum)

/-- Each group contributes its exact geometric budget. The last
doubling only needs the adjacent comparison at the same clock. -/
theorem path_bound (f : PTm 2) (x d J C : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hrows : Γ ⊢[PRAAx] pathRows f x d J C) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f J x) (inst2 f zero x) (d*C) one := by
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let law := pathLaw f (sh x) (sh d) (sh J) (sh C) i
  have h : Γ ⊢[PRAAx] pathLaw f x d J C J := by
    suffices r : Γ ⊢[PRAAx] law.subst (Syn.inst J) by simpa [law,sh,i] using r
    refine qfIndUpTo J (by simp [law,pathLaw,distanceBounded,bounded,RationalArgmin.rationalLE,Fm.QF,le_QF]) ?_ ?_
    · have hD : Γ ⊢[PRAAx] le one (two*unit J) := positive_product _ _ Common.one_le_two (unit_positive _)
      have atZero : Γ ⊢[PRAAx] pathLaw f x d J C zero := by
        exact .andI (le_refl _) (distance_congr (.eqRefl _) (.eqRefl _)
          (((congrMul (.eqRefl _) (monus_self _)).eqTrans (mul_zero _)).eqSymm) (.eqRefl _)
          (distance_refl_zero _ _ hD))
      simpa [law,sh,i] using atZero
    · simp [law,sh,i]
      refine .impI ?_
      let Δ := lt i (sh J) :: law :: Γ.map Fm.shift
      have hd' : Δ ⊢[PRAAx] le one (sh d) := (Order.shift_one_le hd).wk.wk
      have rows : Δ ⊢[PRAAx] pathRows f (sh x) (sh d) (sh J) (sh C) := by
        have lift : law :: Γ.map Fm.shift ⊢[PRAAx] Fm.shift (pathRows f x d J C) :=
          hrows.shift.wk
        simpa only [Δ, sh, Fm.shift, Syn.shift, subst_pathRows] using
          (lift.wk (ψ := lt i (sh J)))
      exact path_step f _ _ _ _ _ hd' Prf.hyp0 Prf.hyp1 rows
  have small : Γ ⊢[PRAAx] le ((C*monus (remaining d J zero) (remaining d J J))*one) (d*C*(two*unit J)) :=
    le_congr (Common.mul_one_right _).eqSymm (by ipra_ring)
      (mul_le_mul_left C (le_congr (.eqRefl _) (remaining_zero d J hd) (Common.monus_le_self _ _)))
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ Common.one_le_two (unit_positive _))
    (le_refl one) small h.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalDyadicVariationBudget
