import IPRADerivations.AnalyticNumberTheory.GRH.ComplexQuarticDyadicTail
import IPRADerivations.AnalyticNumberTheory.GRH.CorrectedCharacterScheduledTail

/-! # A cofinal geometric cutoff tail for the literal raw character evaluator -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterCofinalTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open ComplexQuarticDyadicTail (dyadic subst_dyadic dyadic_succ dyadic_monotone geometric_step)
open CorrectedCharacterScheduledTail (rawFiniteValue literal_raw_window_dyadic)
open GeneratedExponentTables (block count)
open RetainedCharacterDyadicCycle (cycleSamplePrecision)
open NonprincipalExponentCoefficient (valueTable subst_valueTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (f : PTm 2) (q x t : PTm n) : PTm n := sum f (q*dyadic t) x

ipra_subst observation [subst_dyadic]

def shellRows (f : PTm 2) (q x t s C : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift s) ⟶
    distanceBounded (observation f (Syn.shift q) (Syn.shift x) (Syn.shift t+succ (var 0)))
      (observation f (Syn.shift q) (Syn.shift x) (Syn.shift t+var 0)) (Syn.shift C) (unit (Syn.shift t+var 0)))

private def law (f : PTm 2) (q x t s C j : PTm n) : Fm PTm n :=
  le j s ⟶ distanceBounded (observation f q x (t+j)) (observation f q x t)
    (two*C*pred (unit j)) (unit (t+j))

ipra_subst shellRows [Syn.subst_shift, Syn.shift_subst]
ipra_subst law [subst_unit]

private theorem shell_at (f : PTm 2) (q x t s C j : PTm n) (h : Γ ⊢[PRAAx] shellRows f q x t s C)
    (hj : Γ ⊢[PRAAx] lt j s) : Γ ⊢[PRAAx] distanceBounded
      (observation f q x (t+succ j)) (observation f q x (t+j)) C (unit (t+j)) := by
  have he := h.allE j
  simp only [shellRows, Fm.subst_imp, subst_lt, GaussianRationalMetric.subst_distanceBounded,
    subst_observation, subst_unit, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at he
  exact .impE he hj

/-- Summing a finite run of exact geometric cutoff steps loses only a
factor two from the first dyadic radius. -/
theorem cofinal_bound (f : PTm 2) (q x t s C : PTm n) (h : Γ ⊢[PRAAx] shellRows f q x t s C) :
    Γ ⊢[PRAAx] distanceBounded (observation f q x (t+s)) (observation f q x t) (two*C) (unit t) := by
  let Δ := Γ.map Fm.shift
  let sh (v : PTm n) := Syn.shift v
  have hs : Δ ⊢[PRAAx] shellRows f (sh q) (sh x) (sh t) (sh s) (sh C) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_shellRows] using h.shift
  have all : Γ ⊢[PRAAx] .all (law f (sh q) (sh x) (sh t) (sh s) (sh C) (var 0)) := by
    ipra_qfind (by simp [law,distanceBounded,bounded,RationalArgmin.rationalLE,Fm.QF,le_QF]) [sh, subst_law]
    · unfold law
      refine .impI ?_
      have eq : (le zero s :: Γ) ⊢[PRAAx] observation f q x (t+zero) ≐ observation f q x t := by
        apply GaussianRationalFiniteSum.sum_index_congr
        · exact congrMul (.eqRefl q) (congrAp2 powF (congrMul (.eqRefl two) (add_zero t)) (.eqRefl two))
        · exact .eqRefl x
      exact distance_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (distance_radius_mono_same (unit_positive (t+zero)) (zero_le _)
          (GaussianRationalPowerDifference.distance_refl_zero (observation f q x t)
            (unit (t+zero)) (unit_positive (t+zero))))
    · unfold law at *
      refine .impI ?_
      let j : PTm (n+1) := var 0
      let Δj := lt j (sh s) :: law f (sh q) (sh x) (sh t) (sh s) (sh C) j :: Δ
      have hj : Δj ⊢[PRAAx] lt j (sh s) := Prf.hyp0
      have ih : Δj ⊢[PRAAx] law f (sh q) (sh x) (sh t) (sh s) (sh C) j := Prf.hyp1
      exact geometric_step _ _ _ (sh C) (sh t) j
        (shell_at f _ _ _ _ _ j hs.wk.wk hj) (.impE ih (le_trans (le_succ_self j) hj))
  have last : Γ ⊢[PRAAx] law f q x t s C s := by
    simpa only [subst_law,sh,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE s
  have pred_le : Γ ⊢[PRAAx] le (pred (unit s)) (unit s) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive s)).eqSymm (le_succ_self _)
  apply distance_radius_mono _ _ _ _ _ _ (unit_positive (t+s)) (unit_positive t) _
    (.impE last (le_refl s))
  exact le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] two*C*unit t*unit s ≐ (two*C)*(unit t*unit s)).eqTrans
    (congrMul (.eqRefl _) (pw_add two t s).eqSymm)) (mul_le_mul_left (two*C*unit t) pred_le)

def cost (q R : PTm n) : PTm n :=
  (two*(q*(pw (num 3) (num 8)+one)))*(num 3+(num 3*q)*(num 9*R+two))+num 3*(num 3*q)

ipra_subst cost [pw, subst_ap2]

private def sampleData (q ordinal c K p a b tpos tneg den : PTm n) : PTm n :=
  let packet := entry (block q) ordinal
  pairT (pairT q (valueTable (sndT packet) q (fstT packet) c))
    (ComplexQuarticEvaluator.data K p zero a b tpos tneg den)

ipra_subst sampleData [subst_valueTable, Foundations.MasterCertificate.subst_entry,
  GeneratedExponentTables.subst_block, ComplexQuarticEvaluator.subst_data]

private theorem cofinal_index_congr (f : PTm 2) (q x : PTm n) {r t : PTm n} (h : Γ ⊢[PRAAx] r ≐ t) :
    Γ ⊢[PRAAx] observation f q x r ≐ observation f q x t :=
  GaussianRationalFiniteSum.sum_index_congr f
    (congrMul (.eqRefl q) (congrAp2 powF (congrMul (.eqRefl two) h) (.eqRefl two))) (.eqRefl x)

/-- Adjacent complete raw shells, with the same literal clock and
the same phase weights at both ends. -/
theorem literal_shell (t q ordinal u K p a b tpos tneg den R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hStart : Γ ⊢[PRAAx] le R (q*dyadic t)) (hP : Γ ⊢[PRAAx] le (two*t) p)
    (hClock : Γ ⊢[PRAAx] le (num 3*t) u) :
    let x := sampleData q ordinal (cycleSamplePrecision q u) K p a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded
      (observation CorrectedCharacterWeightedTail.body q x (succ t))
      (observation CorrectedCharacterWeightedTail.body q x t) (cost q R) (unit t) := by
  dsimp only
  let J := dyadic t
  let L := num 3*J
  let x := sampleData q ordinal (cycleSamplePrecision q u) K p a b tpos tneg den
  have ht : Γ ⊢[PRAAx] le J (q*J) := le_congr (one_mul J) (.eqRefl _) (mul_le_mul_right J hq)
  have hLen : Γ ⊢[PRAAx] le (q*L) ((num 3*q)*unit (two*t)) :=
    le_congr (.eqRefl _) (by dsimp only [L, J, dyadic]; ipra_ring) (le_refl (q*L))
  have bound := literal_raw_window_dyadic J L q ordinal u K p a b tpos tneg den R t (num 3*q)
    hq hi hb hab hd hR hStart ht hLen hP hClock
  have cut : Γ ⊢[PRAAx] q*J+q*L ≐ q*dyadic (succ t) :=
    (by dsimp only [L]; ipra_ring : Γ ⊢[PRAAx] q*J+q*L ≐ q*(J+L)).eqTrans
      (congrMul (.eqRefl _) (dyadic_succ t).eqSymm)
  exact distance_congr (GaussianRationalFiniteSum.sum_index_congr CorrectedCharacterWeightedTail.body cut
    (.eqRefl x)) (.eqRefl _) (.eqRefl _) (.eqRefl _) bound

set_option maxHeartbeats 300000 in
/-- The literal raw cutoffs use the exact common sampler and phase
clocks throughout every shell between the two original endpoints. -/
theorem literal_raw_cofinal (t s q ordinal u K p a b tpos tneg den R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hStart : Γ ⊢[PRAAx] le R (q*dyadic t)) (hP : Γ ⊢[PRAAx] le (two*(t+s)) p)
    (hClock : Γ ⊢[PRAAx] le (num 3*(t+s)) u) :
    let packet := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    Γ ⊢[PRAAx] distanceBounded
      (rawFiniteValue (q*dyadic (t+s)) (sndT packet) q (fstT packet) c K p a b tpos tneg den)
      (rawFiniteValue (q*dyadic t) (sndT packet) q (fstT packet) c K p a b tpos tneg den)
      (two*cost q R) (unit t) := by
  let x := sampleData q ordinal (cycleSamplePrecision q u) K p a b tpos tneg den
  apply cofinal_bound CorrectedCharacterWeightedTail.body q x t s (cost q R)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift s) :: Γ.map Fm.shift
  let sh (v : PTm n) := Syn.shift v
  let j : PTm (n+1) := var 0
  have hi' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_lt, GeneratedExponentTables.subst_count, sh] using hi.shift.wk
  have hab' : Δ ⊢[PRAAx] le (sh b) (two*sh a) := by simpa [Δ, Fm.shift, Syn.shift, sh] using hab.shift.wk
  have hR' : Δ ⊢[PRAAx] bounded (ComplexPhase.coefficient (sh tpos) (sh tneg) (sh den)) (sh R) one := by
    simpa [Δ, Fm.shift, Syn.shift, sh] using hR.shift.wk
  have start' : Δ ⊢[PRAAx] le (sh R) (sh q*dyadic (sh t)) := by
    simpa [Δ, Fm.shift, Syn.shift, sh, dyadic] using hStart.shift.wk
  have p' : Δ ⊢[PRAAx] le (two*(sh t+sh s)) (sh p) := by
    simpa [Δ, Fm.shift, Syn.shift, sh] using hP.shift.wk
  have u' : Δ ⊢[PRAAx] le (num 3*(sh t+sh s)) (sh u) := by
    simpa [Δ, Fm.shift, Syn.shift, sh] using hClock.shift.wk
  have htj := add_le_add_left (sh t) (le_of_lt (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh s)))
  have st := le_trans start' (mul_le_mul_left (sh q) (dyadic_monotone (le_add_right (sh t) j)))
  have step := literal_shell (sh t+j) (sh q) (sh ordinal) (sh u) (sh K) (sh p)
    (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R) (Order.shift_one_le hq).wk hi'
    (Order.shift_one_le hb).wk hab' (Order.shift_one_le hd).wk hR' st
    (le_trans (mul_le_mul_left two htj) p') (le_trans (mul_le_mul_left (num 3) htj) u')
  let sx := sampleData (sh q) (sh ordinal) (cycleSamplePrecision (sh q) (sh u))
    (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
  have ee := cofinal_index_congr (Γ := Δ) CorrectedCharacterWeightedTail.body (sh q) sx (add_succ (sh t) j).eqSymm
  simpa only [Δ, Syn.shift, sh, j, x, sx, subst_sampleData, subst_cost,
    RetainedCharacterDyadicCycle.subst_cycleSamplePrecision] using
    distance_congr ee (.eqRefl _) (.eqRefl _) (.eqRefl _) step

/-- Every natural cutoff lies below an explicit member of the geometric
sequence when the modulus is positive. -/
theorem cutoff_cofinal (q N : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le N (q*dyadic N) := by
  have hN : Γ ⊢[PRAAx] le N (two*N) :=
    le_congr (.eqRefl _) (by ipra_ring) (le_add_right N N)
  exact le_trans (le_trans (le_succ_self N) (RationalClosure.succ_le_two_pow N))
    (le_trans (GaussianExponentialReference.unit_monotone hN)
      (le_congr (one_mul (dyadic N)) (.eqRefl _) (mul_le_mul_right (dyadic N) hq)))

/-- Both ends of the finite comparison can use the displayed primitive
recursive clocks computed from the later exponent. -/
theorem literal_raw_cofinal_at_clocks (t s q ordinal K a b tpos tneg den R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hStart : Γ ⊢[PRAAx] le R (q*dyadic t)) :
    let packet := entry (block q) ordinal
    let c := cycleSamplePrecision q (num 3*(t+s))
    let p := two*(t+s)
    Γ ⊢[PRAAx] distanceBounded
      (rawFiniteValue (q*dyadic (t+s)) (sndT packet) q (fstT packet) c K p a b tpos tneg den)
      (rawFiniteValue (q*dyadic t) (sndT packet) q (fstT packet) c K p a b tpos tneg den)
      (two*cost q R) (unit t) :=
  literal_raw_cofinal t s q ordinal (num 3*(t+s)) K (two*(t+s)) a b tpos tneg den R hq hi hb hab hd
    hR hStart (le_refl _) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterCofinalTail
