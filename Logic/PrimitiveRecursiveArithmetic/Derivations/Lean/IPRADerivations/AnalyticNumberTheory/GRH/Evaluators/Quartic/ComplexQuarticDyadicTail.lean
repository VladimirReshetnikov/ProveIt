import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticShellTail

/-!
# Finite complex quartic tails from aligned dyadic cutoffs

A whole-period shell begins at a cutoff multiple `2^(2t)` and ends at
most at the next dyadic shell. Clip each successive cutoff at the
requested terminal multiple. The shell errors sum geometrically with
both precisions and the evaluator's actual observations retained.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticDyadicTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open ComplexQuarticEvaluator (finiteValue)

variable {k : Nat} {Γ : List (Fm PTm k)}

def dyadic (t : PTm k) : PTm k := unit (two*t)
private def clipped (M t : PTm k) : PTm k := monus M (monus M (dyadic t))

ipra_subst dyadic [GaussianCoefficientNameBounds.subst_unit]
ipra_subst clipped

/-- The constant in the one-shell estimate on the modulus-aligned clock. -/
def cost (m R : PTm k) : PTm k := num 4*qchP m*(num 3+(num 3*qchP m)*(num 9*R+two))

ipra_subst cost [qchP]

private theorem clipped_terminal (M t : PTm k) (hM : Γ ⊢[PRAAx] le M (dyadic t)) :
    Γ ⊢[PRAAx] clipped M t ≐ M :=
  (congrMonus (.eqRefl _) hM).eqTrans (monus_zero M)

private theorem clipped_clock (M t : PTm k) (h : Γ ⊢[PRAAx] le (dyadic t) M) :
    Γ ⊢[PRAAx] clipped M t ≐ dyadic t := Common.monus_monus_of_le h

private theorem clipped_upper (M t : PTm k) : Γ ⊢[PRAAx] le (clipped M t) (dyadic t) := by
  refine (le_total M (dyadic t)).orE ?_ ?_
  · exact le_congr (clipped_terminal M t Prf.hyp0).eqSymm (.eqRefl _) Prf.hyp0
  · exact le_congr (clipped_clock M t Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)

theorem dyadic_monotone {s t : PTm k} (h : Γ ⊢[PRAAx] le s t) : Γ ⊢[PRAAx] le (dyadic s) (dyadic t) :=
  GaussianExponentialReference.unit_monotone (mul_le_mul_left two h)

theorem dyadic_succ (t : PTm k) : Γ ⊢[PRAAx] dyadic (succ t) ≐ dyadic t+num 3*dyadic t := by
  have e : Γ ⊢[PRAAx] two*succ t ≐ two*t+two := by ipra_ring
  have power : Γ ⊢[PRAAx] pw two two ≐ num 4 :=
    (pw_succ two one).eqTrans ((congrMul (pw_one two) (.eqRefl _)).eqTrans (by ipra_ring))
  exact (congrAp2 powF e (.eqRefl _)).eqTrans ((pw_add two (two*t) two).eqTrans
    ((congrMul (.eqRefl _) power).eqTrans
      (show Γ ⊢[PRAAx] dyadic t*num 4 ≐ dyadic t+num 3*dyadic t by ipra_ring)))

private theorem pred_unit_succ (j : PTm k) : Γ ⊢[PRAAx] pred (unit (succ j)) ≐ two*pred (unit j)+one := by
  have e := Common.pos_of_one_le (unit_positive (Γ := Γ) j)
  have p : Γ ⊢[PRAAx] unit (succ j) ≐ succ (two*pred (unit j)+one) :=
    (pw_succ two j).eqTrans ((congrMul e (.eqRefl _)).eqTrans (by ipra_ring))
  exact (congrPred p).eqTrans (pred_succ _)

private theorem twice_unit (t j : PTm k) : Γ ⊢[PRAAx] unit (t+succ j) ≐ two*unit (t+j) :=
  (congrAp2 powF (add_succ t j) (.eqRefl _)).eqTrans ((pw_succ two (t+j)).eqTrans (mul_comm _ _))

theorem geometric_step (z y x C t j : PTm k)
    (recent : Γ ⊢[PRAAx] distanceBounded z y C (unit (t+j)))
    (prior : Γ ⊢[PRAAx] distanceBounded y x (two*C*pred (unit j)) (unit (t+j))) :
    Γ ⊢[PRAAx] distanceBounded z x (two*C*pred (unit (succ j))) (unit (t+succ j)) := by
  let U := unit (t+j)
  let A := C+two*C*pred (unit j)
  have hU := unit_positive (Γ := Γ) (t+j)
  have sumBound := distance_triangle_same z y x C (two*C*pred (unit j)) U hU recent prior
  have den := twice_unit (Γ := Γ) t j
  have numEq : Γ ⊢[PRAAx] two*C*pred (unit (succ j)) ≐ two*A :=
    (congrMul (.eqRefl _) (pred_unit_succ j)).eqTrans (by dsimp only [A]; ipra_ring)
  apply distance_radius_mono _ _ _ _ _ _ hU (unit_positive (t+succ j)) _ sumBound
  exact le_congr (congrMul (.eqRefl _) den).eqSymm (congrMul numEq (.eqRefl _)).eqSymm
    (le_of_eq_add (d := zero) (by dsimp only [A, U]; ipra_ring))

/-- Adjacent observations of a primitive-recursive path on consecutively
finer dyadic denominators. -/
def geometricPathRows (f : PTm 2) (x t steps C : PTm k) : Fm PTm k :=
  .all (lt (var 0) (Syn.shift steps) ⟶
    distanceBounded (inst2 f (Syn.shift t+succ (var 0)) (Syn.shift x))
      (inst2 f (Syn.shift t+var 0) (Syn.shift x)) (Syn.shift C) (unit (Syn.shift t+var 0)))

private def pathLaw (f : PTm 2) (x t steps C j : PTm k) : Fm PTm k :=
  le j steps ⟶ distanceBounded (inst2 f (t+j) x) (inst2 f t x)
    (two*C*pred (unit j)) (unit (t+j))

ipra_subst geometricPathRows [GaussianCoefficientNameBounds.subst_unit, Syn.subst_shift, Syn.shift_subst]
ipra_subst pathLaw [GaussianCoefficientNameBounds.subst_unit]

private theorem path_step_at (f : PTm 2) (x t steps C j : PTm k)
    (h : Γ ⊢[PRAAx] geometricPathRows f x t steps C) (hj : Γ ⊢[PRAAx] lt j steps) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f (t+succ j) x) (inst2 f (t+j) x) C (unit (t+j)) := by
  have he := h.allE j
  simp only [Fm.subst_imp, subst_lt, GaussianRationalMetric.subst_distanceBounded, subst_inst2,
    GaussianCoefficientNameBounds.subst_unit, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at he
  exact .impE he hj

/-- The exact finite dyadic telescope keeps the finite geometric
numerator and the last dyadic denominator. -/
theorem geometric_path_bound (f : PTm 2) (x t steps C : PTm k)
    (h : Γ ⊢[PRAAx] geometricPathRows f x t steps C) :
    Γ ⊢[PRAAx] distanceBounded (inst2 f (t+steps) x) (inst2 f t x) (two*C*pred (unit steps)) (unit (t+steps)) := by
  let Δ := Γ.map Fm.shift
  let sh (v : PTm k) := Syn.shift v
  have hs : Δ ⊢[PRAAx] geometricPathRows f (sh x) (sh t) (sh steps) (sh C) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_geometricPathRows] using h.shift
  have all : Γ ⊢[PRAAx] .all (pathLaw f (sh x) (sh t) (sh steps) (sh C) (var 0)) := by
    ipra_qfind (by simp [pathLaw,distanceBounded,bounded,RationalArgmin.rationalLE,Fm.QF,le_QF]) [sh,subst_pathLaw]
    · refine .impI ?_
      have eq : (le zero steps :: Γ) ⊢[PRAAx] inst2 f (t+zero) x ≐ inst2 f t x :=
        congrInst2 f (add_zero t) (.eqRefl x)
      exact distance_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (GaussianRationalDistanceOrder.distance_radius_mono_same (unit_positive (t+zero)) (zero_le _)
          (GaussianRationalPowerDifference.distance_refl_zero (inst2 f t x) (unit (t+zero)) (unit_positive (t+zero))))
    · refine .impI ?_
      let j : PTm (k+1) := var 0
      let Δj := lt j (sh steps) :: pathLaw f (sh x) (sh t) (sh steps) (sh C) j :: Δ
      have hj : Δj ⊢[PRAAx] lt j (sh steps) := Prf.hyp0
      have ih : Δj ⊢[PRAAx] pathLaw f (sh x) (sh t) (sh steps) (sh C) j := Prf.hyp1
      exact geometric_step _ _ _ (sh C) (sh t) j
        (path_step_at f _ _ _ _ j hs.wk.wk hj) (.impE ih (le_trans (le_succ_self j) hj))
  have last : Γ ⊢[PRAAx] pathLaw f x t steps C steps := by
    simpa only [subst_pathLaw,sh,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE steps
  exact .impE last (le_refl steps)


private def atMultiple (q M x : PTm k) : PTm k := GaussianRationalFiniteSum.sum ComplexQuarticEvaluator.body (q*M) x

ipra_subst atMultiple [GaussianRationalFiniteSum.subst_sum]

private theorem atMultiple_congr (q x : PTm k) {A B : PTm k} (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx]
    atMultiple q A x ≐ atMultiple q B x :=
  GaussianRationalFiniteSum.sum_index_congr _ (congrMul (.eqRefl _) h) (.eqRefl _)

private theorem clipped_lower (M t L : PTm k) (hLM : Γ ⊢[PRAAx] le L M)
    (hLd : Γ ⊢[PRAAx] le L (dyadic t)) : Γ ⊢[PRAAx] le L (clipped M t) := by
  refine (le_total M (dyadic t)).orE ?_ ?_
  · exact le_congr (.eqRefl _) (clipped_terminal M t Prf.hyp0).eqSymm hLM.wk
  · exact le_congr (.eqRefl _) (clipped_clock M t Prf.hyp0).eqSymm hLd.wk

private theorem clipped_step (M t K p m a b tpos tneg den R : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (qchP m*dyadic t)) (hP : Γ ⊢[PRAAx] le (two*t) p) :
    let q := qchP m
    let x := ComplexQuarticEvaluator.data K p m a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (atMultiple q (clipped M (succ t)) x) (atMultiple q (clipped M t) x) (cost m R) (unit t) := by
  dsimp only
  let q := qchP m
  let x := ComplexQuarticEvaluator.data K p m a b tpos tneg den
  have hU := unit_positive (Γ := Γ) t
  have hAdvance := dyadic_monotone (Γ := Γ) (le_succ_self t)
  refine (le_total M (dyadic t)).orE ?_ ?_
  · have hM : (le M (dyadic t) :: Γ) ⊢[PRAAx] le M (dyadic t) := Prf.hyp0
    have prev := atMultiple_congr q x (clipped_terminal M t hM)
    have next := atMultiple_congr q x (clipped_terminal M (succ t) (le_trans hM hAdvance.wk))
    have refl := GaussianRationalPowerDifference.distance_refl_zero (Γ := le M (dyadic t) :: Γ) (atMultiple q M x) (unit t) hU.wk
    exact distance_congr next.eqSymm prev.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ (cost m R) (unit t) hU.wk hU.wk
        (le_congr (by ipra_ring) (.eqRefl _) (zero_le _)) refl)
  · let Δ := le (dyadic t) M :: Γ
    let J := dyadic t
    let B := clipped M (succ t)
    let L := monus B J
    have hM : Δ ⊢[PRAAx] le J M := Prf.hyp0
    have prev := atMultiple_congr q x (clipped_clock M t hM)
    have hB := clipped_lower M (succ t) J hM hAdvance.wk
    have eqB : Δ ⊢[PRAAx] B ≐ J+L := eq_add_of_le hB
    have room : Δ ⊢[PRAAx] le (J+L) (J+num 3*J) :=
      le_congr eqB (dyadic_succ t) (clipped_upper M (succ t))
    have hLength : Δ ⊢[PRAAx] le L (num 3*J) :=
      le_of_add_le_add_right (le_congr (add_comm _ _) (add_comm _ _) room)
    have hLen : Δ ⊢[PRAAx] le (q*L) ((num 3*q)*unit (two*t)) :=
      le_congr (.eqRefl _) (by change Δ ⊢[PRAAx] q*(num 3*J) ≐ (num 3*q)*J; ipra_ring) (mul_le_mul_left q hLength)
    have hq : Δ ⊢[PRAAx] le one q := le_congr (.eqRefl _) (prime_eq_succ_pred hp.wk).eqSymm (Common.one_le_succ _)
    have ht : Δ ⊢[PRAAx] le J (q*J) := le_congr (one_mul J) (.eqRefl _) (mul_le_mul_right J hq)
    have shell := ComplexQuarticShellTail.aligned_window_dyadic J L K p m a b tpos tneg den R t (num 3*q)
      hp.wk hb.wk hab.wk hd.wk hR.wk hRs.wk ht hLen hP.wk
    have cut : Δ ⊢[PRAAx] q*J+q*L ≐ q*B := (by ipra_ring : Δ ⊢[PRAAx] q*J+q*L ≐ q*(J+L)).eqTrans
      (congrMul (.eqRefl _) eqB.eqSymm)
    have next := GaussianRationalFiniteSum.sum_index_congr ComplexQuarticEvaluator.body cut (.eqRefl x)
    exact distance_congr next prev.eqSymm (.eqRefl _) (.eqRefl _) shell

private def shellRows (M t s q C x : PTm k) : Fm PTm k := .all
  (lt (var 0) (Syn.shift s) ⟶ distanceBounded
    (atMultiple (Syn.shift q) (clipped (Syn.shift M) (Syn.shift t+succ (var 0))) (Syn.shift x))
    (atMultiple (Syn.shift q) (clipped (Syn.shift M) (Syn.shift t+var 0)) (Syn.shift x))
    (Syn.shift C) (unit (Syn.shift t+var 0)))

private def geometricLaw (M t s q C x j : PTm k) : Fm PTm k := le j s ⟶ distanceBounded
  (atMultiple q (clipped M (t+j)) x) (atMultiple q (dyadic t) x) (two*C*pred (unit j)) (unit (t+j))

ipra_subst shellRows [Syn.subst_shift, Syn.shift_subst, GaussianCoefficientNameBounds.subst_unit]
ipra_subst geometricLaw [GaussianCoefficientNameBounds.subst_unit]

private theorem shell_at (M t s q C x j : PTm k) (h : Γ ⊢[PRAAx] shellRows M t s q C x)
    (hj : Γ ⊢[PRAAx] lt j s) : Γ ⊢[PRAAx] distanceBounded
      (atMultiple q (clipped M (t+succ j)) x) (atMultiple q (clipped M (t+j)) x) C (unit (t+j)) := by
  have row : Γ ⊢[PRAAx] lt j s ⟶ distanceBounded (atMultiple q (clipped M (t+succ j)) x)
      (atMultiple q (clipped M (t+j)) x) C (unit (t+j)) := by
    simpa only [shellRows,Fm.subst_imp,subst_lt,GaussianRationalMetric.subst_distanceBounded,subst_atMultiple,
      subst_clipped,GaussianCoefficientNameBounds.subst_unit,PTm.subst_add,ConciseIPRA.PTm.subst_succ,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE j
  exact .impE row hj

private theorem sum_shells (M t s q C x : PTm k) (hStart : Γ ⊢[PRAAx] le (dyadic t) M)
    (h : Γ ⊢[PRAAx] shellRows M t s q C x) : Γ ⊢[PRAAx] distanceBounded
      (atMultiple q (clipped M (t+s)) x) (atMultiple q (dyadic t) x) (two*C*pred (unit s)) (unit (t+s)) := by
  let Δ := Γ.map Fm.shift
  let sh (v : PTm k) := Syn.shift v
  have rs : Δ ⊢[PRAAx] shellRows (sh M) (sh t) (sh s) (sh q) (sh C) (sh x) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_shellRows] using h.shift
  have all : Γ ⊢[PRAAx] .all (geometricLaw (sh M) (sh t) (sh s) (sh q) (sh C) (sh x) (var 0)) := by
    ipra_qfind (by simp [geometricLaw,distanceBounded,bounded,RationalArgmin.rationalLE,Fm.QF,le_QF]) [sh, subst_geometricLaw]
    · unfold geometricLaw
      refine .impI ?_
      let v := atMultiple q (dyadic t) x
      have trim : (le zero s :: Γ) ⊢[PRAAx] clipped M (t+zero) ≐ clipped M t := by
        ipra_congr (clipped (var 0) (var 1) : PTm 2) with [.eqRefl _,add_zero _]
      have ec := trim.eqTrans (clipped_clock M t hStart.wk)
      have read := atMultiple_congr q x ec
      have hU := unit_positive (Γ := le zero s :: Γ) (t+zero)
      have hd := GaussianRationalPowerDifference.distance_refl_zero v (unit (t+zero)) hU
      exact distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (distance_radius_mono _ _ _ _ (two*C*pred (unit zero)) (unit (t+zero)) hU hU
          (le_congr (by ipra_ring) (.eqRefl _) (zero_le _)) hd)
    · unfold geometricLaw at *
      refine .impI ?_
      let j : PTm (k+1) := var 0
      let Δj := lt j (sh s) :: geometricLaw (sh M) (sh t) (sh s) (sh q) (sh C) (sh x) j :: Δ
      have hj : Δj ⊢[PRAAx] lt j (sh s) := Prf.hyp0
      have ih : Δj ⊢[PRAAx] geometricLaw (sh M) (sh t) (sh s) (sh q) (sh C) (sh x) j := Prf.hyp1
      exact geometric_step _ _ _ (sh C) (sh t) j
        (shell_at _ _ _ _ _ _ j rs.wk.wk hj) (.impE ih (le_trans (le_succ_self j) hj))
  have inst : Γ ⊢[PRAAx] geometricLaw M t s q C x s := by
    simpa only [subst_geometricLaw,sh,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE s
  exact .impE inst (le_refl _)

/-- A finite tail of the literal evaluator from `q·2^(2t)` to any aligned
endpoint `qM` reached by shell `s` is at most twice the first shell budget.
The fixed phase precision covers all shells through `t+s`, and the root precision is arbitrary. -/
theorem aligned_finite_tail (M t s K p m a b tpos tneg den R : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (qchP m*unit (two*t)))
    (hStart : Γ ⊢[PRAAx] le (unit (two*t)) M) (hEnd : Γ ⊢[PRAAx] le M (unit (two*(t+s))))
    (hP : Γ ⊢[PRAAx] le (two*(t+s)) p) :
    Γ ⊢[PRAAx] distanceBounded (finiteValue (qchP m*M) K p m a b tpos tneg den)
      (finiteValue (qchP m*unit (two*t)) K p m a b tpos tneg den) (two*cost m R) (unit t) := by
  let q := qchP m
  let x := ComplexQuarticEvaluator.data K p m a b tpos tneg den
  let C := cost m R
  have shells : Γ ⊢[PRAAx] shellRows M t s q C x := by
    refine .allI (.impI ?_)
    let Δ := Γ.map Fm.shift
    let sh (v : PTm k) := Syn.shift v
    let j : PTm (k+1) := var 0
    let Δj := lt j (sh s) :: Δ
    have hj : Δj ⊢[PRAAx] lt j (sh s) := Prf.hyp0
    have hp' := AnalyticNumberTheory.Fermat.prime_shift hp
    rw [qch_shift_P] at hp'
    have hab' : Δ ⊢[PRAAx] le (sh b) (two*sh a) := by simpa [Δ,sh,Fm.shift,Syn.shift] using hab.shift
    have hR' : Δ ⊢[PRAAx] bounded (ComplexPhase.coefficient (sh tpos) (sh tneg) (sh den)) (sh R) one := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hR.shift
    have hRs' : Δ ⊢[PRAAx] le (sh R) (qchP (sh m)*dyadic (sh t)) := by
      simpa [Δ,sh,Fm.shift,Syn.shift,dyadic,qchP,two] using hRs.shift
    have hP' : Δ ⊢[PRAAx] le (two*(sh t+sh s)) (sh p) := by
      simpa [Δ,sh,Fm.shift,Syn.shift] using hP.shift
    have hr : Δj ⊢[PRAAx] le (sh R) (qchP (sh m)*dyadic (sh t+j)) := le_trans hRs'.wk (mul_le_mul_left (qchP (sh m)) (dyadic_monotone (le_add_right (sh t) j)))
    have precision := le_trans (mul_le_mul_left two (add_le_add_left (sh t) (le_of_lt hj))) hP'.wk
    have step := clipped_step (sh M) (sh t+j) (sh K) (sh p) (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R)
      hp'.wk (Order.shift_one_le hb).wk hab'.wk (Order.shift_one_le hd).wk hR'.wk hr precision
    have nextIndex : Δj ⊢[PRAAx] clipped (sh M) (succ (sh t+j)) ≐ clipped (sh M) (sh t+succ j) := by
      ipra_congr (clipped (var 0) (var 1) : PTm 2) with [.eqRefl _,(add_succ (sh t) j).eqSymm]
    have next := atMultiple_congr (qchP (sh m))
      (ComplexQuarticEvaluator.data (sh K) (sh p) (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)) nextIndex
    have qShift : Syn.shift q = qchP (sh m) := qch_shift_P m
    have xShift : Syn.shift x = ComplexQuarticEvaluator.data (sh K) (sh p) (sh m) (sh a) (sh b) (sh tpos) (sh tneg) (sh den) :=
      ComplexQuarticEvaluator.shift_data K p m a b tpos tneg den
    have cShift : Syn.shift C = cost (sh m) (sh R) := by simp only [C,sh,Syn.shift,subst_cost]
    change Δj ⊢[PRAAx] distanceBounded
      (atMultiple (Syn.shift q) (clipped (sh M) (sh t+succ j)) (Syn.shift x))
      (atMultiple (Syn.shift q) (clipped (sh M) (sh t+j)) (Syn.shift x)) (Syn.shift C) (unit (sh t+j))
    rw [qShift,xShift,cShift]
    exact distance_congr next (.eqRefl _) (.eqRefl _) (.eqRefl _) step
  have rigorous := sum_shells M t s q C x hStart shells
  have last := atMultiple_congr q x (clipped_terminal M (t+s) hEnd)
  have actual : Γ ⊢[PRAAx] distanceBounded (atMultiple q M x) (atMultiple q (dyadic t) x)
      (two*C*pred (unit s)) (unit (t+s)) := distance_congr last (.eqRefl _) (.eqRefl _) (.eqRefl _) rigorous
  have pred_le : Γ ⊢[PRAAx] le (pred (unit s)) (unit s) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive s)).eqSymm (le_succ_self _)
  change Γ ⊢[PRAAx] distanceBounded (atMultiple q M x) (atMultiple q (dyadic t) x) (two*C) (unit t)
  apply distance_radius_mono _ _ _ _ (two*C) (unit t) (unit_positive (t+s)) (unit_positive t) _ actual
  have pay := mul_le_mul_left (two*C*unit t) pred_le
  exact le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] two*C*unit t*unit s ≐ (two*C)*(unit t*unit s)).eqTrans
    (congrMul (.eqRefl _) (pw_add two t s).eqSymm)) pay

/-- A primitive-recursive precision suffices for every aligned finite endpoint beyond the starting cutoff. -/
theorem aligned_terminal_clock (M t K m a b tpos tneg den R : PTm k)
    (hp : Γ ⊢[PRAAx] Primes.prime (qchP m)) (hb : Γ ⊢[PRAAx] le one b)
    (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (qchP m*unit (two*t))) (hStart : Γ ⊢[PRAAx] le (unit (two*t)) M) :
    let p := two*(t+M)
    Γ ⊢[PRAAx] distanceBounded (finiteValue (qchP m*M) K p m a b tpos tneg den)
      (finiteValue (qchP m*unit (two*t)) K p m a b tpos tneg den) (two*cost m R) (unit t) := by
  have hExponent : Γ ⊢[PRAAx] le M (two*(t+M)) :=
    le_trans (le_add_left M t) (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (t+M) (t+M)))
  have hM : Γ ⊢[PRAAx] le M (unit M) :=
    le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow M)
  exact aligned_finite_tail M t M K _ m a b tpos tneg den R hp hb hab hd hR hRs hStart
    (le_trans hM (GaussianExponentialReference.unit_monotone hExponent)) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticDyadicTail
