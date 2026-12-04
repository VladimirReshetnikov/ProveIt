import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticDyadicTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.CorrectedCharacterScheduledTail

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
open ComplexQuarticDyadicTail (dyadic subst_dyadic geometric_step)
open CorrectedCharacterScheduledTail (rawFiniteValue literal_raw_window_geometric)
open GeneratedExponentTables (block count)
open RetainedCharacterDyadicCycle (cycleSamplePrecision)
open NonprincipalExponentCoefficient (valueTable subst_valueTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (f : PTm 2) (q x t : PTm n) : PTm n := sum f (q*dyadic t) x

ipra_subst observation [subst_dyadic]

def geometricObservation (f : PTm 2) (q x d t : PTm n) : PTm n := sum f (q*unit (d*t)) x

ipra_subst geometricObservation [subst_unit]

def geometricRows (f : PTm 2) (q x d t s C : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift s) ⟶
    distanceBounded (geometricObservation f (Syn.shift q) (Syn.shift x) (Syn.shift d) (Syn.shift t+succ (var 0)))
      (geometricObservation f (Syn.shift q) (Syn.shift x) (Syn.shift d) (Syn.shift t+var 0)) (Syn.shift C) (unit (Syn.shift t+var 0)))

private def law (f : PTm 2) (q x d t s C j : PTm n) : Fm PTm n :=
  le j s ⟶ distanceBounded (geometricObservation f q x d (t+j)) (geometricObservation f q x d t)
    (two*C*pred (unit j)) (unit (t+j))

ipra_subst geometricRows [Syn.subst_shift, Syn.shift_subst]
ipra_subst law [subst_unit]

private theorem shell_at (f : PTm 2) (q x d t s C j : PTm n) (h : Γ ⊢[PRAAx] geometricRows f q x d t s C)
    (hj : Γ ⊢[PRAAx] lt j s) : Γ ⊢[PRAAx] distanceBounded
      (geometricObservation f q x d (t+succ j)) (geometricObservation f q x d (t+j)) C (unit (t+j)) := by
  have he := h.allE j
  simp only [geometricRows, Fm.subst_imp, subst_lt, GaussianRationalMetric.subst_distanceBounded,
    subst_geometricObservation, subst_unit, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at he
  exact .impE he hj

/-- Summing a finite run of exact geometric cutoff steps loses only a
factor two from the first dyadic radius. -/
theorem geometric_cofinal_bound (f : PTm 2) (q x d t s C : PTm n) (h : Γ ⊢[PRAAx] geometricRows f q x d t s C) :
    Γ ⊢[PRAAx] distanceBounded (geometricObservation f q x d (t+s)) (geometricObservation f q x d t) (two*C) (unit t) := by
  let Δ := Γ.map Fm.shift
  let sh (v : PTm n) := Syn.shift v
  have hs : Δ ⊢[PRAAx] geometricRows f (sh q) (sh x) (sh d) (sh t) (sh s) (sh C) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_geometricRows] using h.shift
  have all : Γ ⊢[PRAAx] .all (law f (sh q) (sh x) (sh d) (sh t) (sh s) (sh C) (var 0)) := by
    ipra_qfind (by simp [law,distanceBounded,bounded,RationalArgmin.rationalLE,Fm.QF,le_QF]) [sh, subst_law]
    · unfold law
      refine .impI ?_
      have eq : (le zero s :: Γ) ⊢[PRAAx] geometricObservation f q x d (t+zero) ≐ geometricObservation f q x d t := by
        apply GaussianRationalFiniteSum.sum_index_congr
        · exact congrMul (.eqRefl q) (congrAp2 powF (congrMul (.eqRefl d) (add_zero t)) (.eqRefl two))
        · exact .eqRefl x
      exact distance_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
        (distance_radius_mono_same (unit_positive (t+zero)) (zero_le _)
          (GaussianRationalPowerDifference.distance_refl_zero (geometricObservation f q x d t)
            (unit (t+zero)) (unit_positive (t+zero))))
    · unfold law at *
      refine .impI ?_
      let j : PTm (n+1) := var 0
      let Δj := lt j (sh s) :: law f (sh q) (sh x) (sh d) (sh t) (sh s) (sh C) j :: Δ
      have hj : Δj ⊢[PRAAx] lt j (sh s) := Prf.hyp0
      have ih : Δj ⊢[PRAAx] law f (sh q) (sh x) (sh d) (sh t) (sh s) (sh C) j := Prf.hyp1
      exact geometric_step _ _ _ (sh C) (sh t) j
        (shell_at f _ _ _ _ _ _ j hs.wk.wk hj) (.impE ih (le_trans (le_succ_self j) hj))
  have last : Γ ⊢[PRAAx] law f q x d t s C s := by
    simpa only [subst_law,sh,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE s
  have pred_le : Γ ⊢[PRAAx] le (pred (unit s)) (unit s) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive s)).eqSymm (le_succ_self _)
  apply distance_radius_mono _ _ _ _ _ _ (unit_positive (t+s)) (unit_positive t) _
    (.impE last (le_refl s))
  exact le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] two*C*unit t*unit s ≐ (two*C)*(unit t*unit s)).eqTrans
    (congrMul (.eqRefl _) (pw_add two t s).eqSymm)) (mul_le_mul_left (two*C*unit t) pred_le)

def shellRows (f : PTm 2) (q x t s C : PTm n) : Fm PTm n := geometricRows f q x two t s C

ipra_subst shellRows [two, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- Cofinal bound for the original cutoff ratios. -/
theorem cofinal_bound (f : PTm 2) (q x t s C : PTm n) (h : Γ ⊢[PRAAx] shellRows f q x t s C) :
    Γ ⊢[PRAAx] distanceBounded (observation f q x (t+s)) (observation f q x t) (two*C) (unit t) :=
  geometric_cofinal_bound f q x two t s C h

def cost (q R : PTm n) : PTm n :=
  (two*(q*(pw (num 3) (num 8)+one)))*(num 3+(num 3*q)*(num 9*R+two))+num 3*(num 3*q)

ipra_subst cost [pw, subst_ap2]

def geometricCost (q R d : PTm n) : PTm n :=
  (two*(q*(pw (num 3) (num 8)+one)))*(num 3+(pred (unit d)*q)*(num 9*R+two))+num 3*(pred (unit d)*q)

ipra_subst geometricCost [pw, subst_ap2, subst_unit]

private theorem geometric_cost_two (q R : PTm n) :
    Γ ⊢[PRAAx] geometricCost q R two ≐ cost q R := by
  have e : Γ ⊢[PRAAx] pred (unit two) ≐ num 3 :=
    (congrPred (pw_numeral 2 2)).eqTrans (pred_succ (num 3))
  have eq := congrMul e (.eqRefl q)
  exact congrAdd
    (congrMul (.eqRefl _) (congrAdd (.eqRefl _) (congrMul eq (.eqRefl _))))
    (congrMul (.eqRefl _) eq)

private def sampleData (q ordinal c K p a b tpos tneg den : PTm n) : PTm n :=
  let packet := entry (block q) ordinal
  pairT (pairT q (valueTable (sndT packet) q (fstT packet) c))
    (ComplexQuarticEvaluator.data K p zero a b tpos tneg den)

ipra_subst sampleData [subst_valueTable, Foundations.MasterCertificate.subst_entry,
  GeneratedExponentTables.subst_block, ComplexQuarticEvaluator.subst_data]

private theorem geometric_index_congr (f : PTm 2) (q x d : PTm n) {r t : PTm n} (h : Γ ⊢[PRAAx] r ≐ t) :
    Γ ⊢[PRAAx] geometricObservation f q x d r ≐ geometricObservation f q x d t :=
  GaussianRationalFiniteSum.sum_index_congr f
    (congrMul (.eqRefl q) (congrAp2 powF (congrMul (.eqRefl d) h) (.eqRefl two))) (.eqRefl x)

/-- Adjacent complete raw shells, with the same literal clock and
the same phase weights at both ends. -/
theorem literal_geometric_shell (t q ordinal u K p a b tpos tneg den R d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hStart : Γ ⊢[PRAAx] le R (q*unit (d*t))) (hP : Γ ⊢[PRAAx] le (d*t) p)
    (hClock : Γ ⊢[PRAAx] le ((d+one)*t) u) :
    let x := sampleData q ordinal (cycleSamplePrecision q u) K p a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded
      (geometricObservation CorrectedCharacterWeightedTail.body q x d (succ t))
      (geometricObservation CorrectedCharacterWeightedTail.body q x d t) (geometricCost q R d) (unit t) := by
  dsimp only
  let J := unit (d*t)
  let jump := pred (unit d)
  let L := jump*J
  let x := sampleData q ordinal (cycleSamplePrecision q u) K p a b tpos tneg den
  have ht : Γ ⊢[PRAAx] le J (q*J) := le_congr (one_mul J) (.eqRefl _) (mul_le_mul_right J hq)
  have hLen : Γ ⊢[PRAAx] le (q*L) ((jump*q)*J) :=
    le_congr (.eqRefl _) (by dsimp only [L]; ipra_ring) (le_refl (q*L))
  have bound := literal_raw_window_geometric J L q ordinal u K p a b tpos tneg den R d t (jump*q)
    hq hi hb hab hd hR hStart ht hLen hP hClock
  have he : Γ ⊢[PRAAx] unit d ≐ jump+one :=
    (Common.pos_of_one_le (unit_positive d)).eqTrans (succ_eq_add_one jump)
  have grow : Γ ⊢[PRAAx] unit (d*succ t) ≐ unit d*J :=
    (congrAp2 powF (by ipra_ring) (.eqRefl two)).eqTrans (pw_add two d (d*t))
  have cut : Γ ⊢[PRAAx] q*J+q*L ≐ q*unit (d*succ t) :=
    (by dsimp only [L]; ipra_ring : Γ ⊢[PRAAx] q*J+q*L ≐ q*((jump+one)*J)).eqTrans
      (congrMul (.eqRefl _) ((congrMul he.eqSymm (.eqRefl _)).eqTrans grow.eqSymm))
  exact distance_congr (GaussianRationalFiniteSum.sum_index_congr CorrectedCharacterWeightedTail.body cut
    (.eqRefl x)) (.eqRefl _) (.eqRefl _) (.eqRefl _) bound

set_option maxHeartbeats 300000 in
/-- The literal raw cutoffs use the exact common sampler and phase
clocks throughout every shell between the two original endpoints. -/
theorem literal_raw_geometric_cofinal (t s q ordinal u K p a b tpos tneg den R d : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hStart : Γ ⊢[PRAAx] le R (q*unit (d*t))) (hP : Γ ⊢[PRAAx] le (d*(t+s)) p)
    (hClock : Γ ⊢[PRAAx] le ((d+one)*(t+s)) u) :
    let packet := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    Γ ⊢[PRAAx] distanceBounded
      (rawFiniteValue (q*unit (d*(t+s))) (sndT packet) q (fstT packet) c K p a b tpos tneg den)
      (rawFiniteValue (q*unit (d*t)) (sndT packet) q (fstT packet) c K p a b tpos tneg den)
      (two*geometricCost q R d) (unit t) := by
  let x := sampleData q ordinal (cycleSamplePrecision q u) K p a b tpos tneg den
  apply geometric_cofinal_bound CorrectedCharacterWeightedTail.body q x d t s (geometricCost q R d)
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift s) :: Γ.map Fm.shift
  let sh (v : PTm n) := Syn.shift v
  let j : PTm (n+1) := var 0
  have hi' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa only [Δ, Fm.shift, Syn.shift, subst_lt, GeneratedExponentTables.subst_count, sh] using hi.shift.wk
  have hab' : Δ ⊢[PRAAx] le (sh b) (sh d*sh a) := by simpa [Δ, Fm.shift, Syn.shift, sh] using hab.shift.wk
  have hR' : Δ ⊢[PRAAx] bounded (ComplexPhase.coefficient (sh tpos) (sh tneg) (sh den)) (sh R) one := by
    simpa [Δ, Fm.shift, Syn.shift, sh] using hR.shift.wk
  have start' : Δ ⊢[PRAAx] le (sh R) (sh q*unit (sh d*sh t)) := by
    simpa [Δ, Fm.shift, Syn.shift, sh, subst_unit] using hStart.shift.wk
  have p' : Δ ⊢[PRAAx] le (sh d*(sh t+sh s)) (sh p) := by
    simpa [Δ, Fm.shift, Syn.shift, sh] using hP.shift.wk
  have u' : Δ ⊢[PRAAx] le ((sh d+one)*(sh t+sh s)) (sh u) := by
    simpa [Δ, Fm.shift, Syn.shift, sh] using hClock.shift.wk
  have htj := add_le_add_left (sh t) (le_of_lt (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh s)))
  have st := le_trans start' (mul_le_mul_left (sh q)
    (GaussianExponentialReference.unit_monotone (mul_le_mul_left (sh d) (le_add_right (sh t) j))))
  have step := literal_geometric_shell (sh t+j) (sh q) (sh ordinal) (sh u) (sh K) (sh p)
    (sh a) (sh b) (sh tpos) (sh tneg) (sh den) (sh R) (sh d) (Order.shift_one_le hq).wk hi'
    (Order.shift_one_le hb).wk hab' (Order.shift_one_le hd).wk hR' st
    (le_trans (mul_le_mul_left (sh d) htj) p') (le_trans (mul_le_mul_left (sh d+one) htj) u')
  let sx := sampleData (sh q) (sh ordinal) (cycleSamplePrecision (sh q) (sh u))
    (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg) (sh den)
  have ee := geometric_index_congr (Γ := Δ) CorrectedCharacterWeightedTail.body (sh q) sx (sh d) (add_succ (sh t) j).eqSymm
  simpa only [Δ, Syn.shift, sh, j, x, sx, subst_sampleData, subst_geometricCost,
    RetainedCharacterDyadicCycle.subst_cycleSamplePrecision] using
    distance_congr ee (.eqRefl _) (.eqRefl _) (.eqRefl _) step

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
  exact distance_congr (.eqRefl _) (.eqRefl _) (geometric_cost_two q R) (.eqRefl _)
    (literal_geometric_shell t q ordinal u K p a b tpos tneg den R two hq hi hb hab hd hR hStart hP
      (le_congr (by ipra_ring) (.eqRefl _) hClock))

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
  dsimp only
  exact distance_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl two) (geometric_cost_two q R)) (.eqRefl _)
    (literal_raw_geometric_cofinal t s q ordinal u K p a b tpos tneg den R two hq hi hb hab hd hR hStart hP
      (le_congr (by ipra_ring) (.eqRefl _) hClock))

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
