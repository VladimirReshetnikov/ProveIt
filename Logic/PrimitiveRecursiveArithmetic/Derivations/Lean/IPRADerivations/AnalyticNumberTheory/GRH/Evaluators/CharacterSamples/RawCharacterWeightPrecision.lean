import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticPrecision

/-! # Growing the rounding precision of the literal raw character weights -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterWeightPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CharacterMeanZeroTable (rowBody row_body_at)
open ComplexQuarticDyadicTail (dyadic)
open ComplexQuarticVariation (weight weightedPhase)
open CorrectedCharacterScheduledTail (tableData subst_tableData body_at rawFiniteValue)
open CorrectedCharacterWeightedTail (body)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianPeriodicSums (rowRadius subst_rowRadius row_radius_at)
open GeneratedExponentTables (block count subst_block)
open NonprincipalExponentCoefficient (valueTable subst_valueTable)
open RawCharacterPrecision (cutoffClock cutoff_work cofinalSample cofinalCost cofinal_sample_cauchy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual normalized weight at two arbitrary ordered precisions. -/
theorem weight_later (K K' a b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hK : Γ ⊢[PRAAx] le K K') :
    Γ ⊢[PRAAx] distanceBounded (weight K' a b N) (weight K a b N) one (unit K) := by
  let r := monus K' K
  have hWeight := ComplexQuarticEvaluator.scaled_weight_precision ComplexLogarithmRemainder.oneCode
    K r a b N hb (le_congr GaussianL1.norm1_one.eqSymm (.eqRefl _) (le_refl one))
  have e : Γ ⊢[PRAAx] weight (K+r) a b N ≐ weight K' a b N := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [(eq_add_of_le hK).eqSymm,.eqRefl _,.eqRefl _,.eqRefl _]
  exact distance_congr e (.eqRefl _) (.eqRefl _) (.eqRefl _) hWeight

theorem weighted_phase_later (K K' p a b tpos tneg den N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hK : Γ ⊢[PRAAx] le K K') (hN : Γ ⊢[PRAAx] ComplexPhase.source N den) :
    Γ ⊢[PRAAx] distanceBounded
      (weightedPhase K' p a b tpos tneg den N) (weightedPhase K p a b tpos tneg den N) (num 3) (unit K) := by
  let v := ComplexPhase.sample p N tpos tneg den
  exact distance_congr (GaussianRationalPowerAlgebra.qmul_commutative v (weight K' a b N))
    (GaussianRationalPowerAlgebra.qmul_commutative v (weight K a b N)) (Common.mul_one_right (num 3)) (.eqRefl _)
    (GaussianRationalRoundedPower.distance_mul_left_one (unit_positive K)
      (ComplexPhaseMagnitude.sample_bound_three p N tpos tneg den hN) (weight_later K K' a b N hb hK))

def rowWeightCost : PTm n := pw (num 3) (num 8)*num 3

ipra_subst rowWeightCost [pw, subst_ap2]

/-- Refining the weight precision alone compares the exact raw
evaluators at the same arbitrary cutoff and identical other clocks. -/
theorem same_cutoff_weight (N q ordinal c K K' p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den) (hK : Γ ⊢[PRAAx] le K K') :
    let T := entry (block q) ordinal
    Γ ⊢[PRAAx] distanceBounded
      (rawFiniteValue N (sndT T) q (fstT T) c K' p a b tpos tneg den)
      (rawFiniteValue N (sndT T) q (fstT T) c K p a b tpos tneg den)
      (N*rowWeightCost) (unit K) := by
  let T := entry (block q) ordinal
  let V := valueTable (sndT T) q (fstT T) c
  let x := tableData V q K' p a b tpos tneg den
  let y := tableData V q K p a b tpos tneg den
  have hCap : Γ ⊢[PRAAx] rowRadius rowBody q V (pw (num 3) (num 8)) one :=
    CorrectedCharacterAbel.retained_original_radius q ordinal c hq hi
  refine GaussianRationalRiemannRefinement.sum_distance body body N x y rowWeightCost (unit K)
    (unit_positive K) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let r := rem (succ i) (s q)
  let Ts := entry (block (s q)) (s ordinal)
  let Vs := valueTable (sndT Ts) (s q) (fstT Ts) (s c)
  have hCap' : Δ ⊢[PRAAx] rowRadius rowBody (s q) Vs (pw (num 3) (num 8)) one := by
    simpa only [Δ,Fm.shift,Syn.shift,s,Vs,V,Ts,T,subst_rowRadius,subst_valueTable,subst_block,subst_entry,
      subst_fstT,subst_sndT,pw,subst_ap2,PTm.subst_num,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hCap.shift.wk
  have hr : Δ ⊢[PRAAx] lt r (s q) :=
    Multiplicative.rem_lt' (Common.pos_of_one_le (Order.shift_one_le hq).wk) (succ i)
  have cap := row_radius_at rowBody _ _ _ _ _ hCap' hr
  rw [row_body_at] at cap
  have phase := weighted_phase_later (Γ := Δ) (s K) (s K') (s p) (s a) (s b) (s tpos) (s tneg)
    (s den) (succ i) (Order.shift_one_le hb).wk (Order.shift_le hK).wk
    (.andI (Common.one_le_succ i) (Order.shift_one_le hd).wk)
  have prod := GaussianRationalRoundedPower.distance_mul_left_one (unit_positive (s K)) cap phase
  have result : Δ ⊢[PRAAx] distanceBounded
      (inst2 body i (tableData Vs (s q) (s K') (s p) (s a) (s b) (s tpos) (s tneg) (s den)))
      (inst2 body i (tableData Vs (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den)))
      rowWeightCost (unit (s K)) := by
    unfold rowWeightCost
    exact distance_congr (body_at Vs (s q) (s K') (s p) (s a) (s b) (s tpos) (s tneg) (s den) i).eqSymm
      (body_at Vs (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) i).eqSymm (.eqRefl _) (.eqRefl _) prod
  simpa only [Δ,Syn.shift,s,i,x,y,V,T,Vs,Ts,subst_tableData,subst_valueTable,subst_block,subst_entry,
    subst_fstT,subst_sndT,subst_rowWeightCost,subst_unit] using result

/-- A weight clock with one additional bit for each geometric shell. -/
def weightClock (q t : PTm n) : PTm n := cutoffClock q t+t

def cofinalWeightSample (t q ordinal a b tpos tneg den : PTm n) : PTm n :=
  cofinalSample t q ordinal (weightClock q t) a b tpos tneg den

def cofinalWeightCost (q R : PTm n) : PTm n := cofinalCost q R+rowWeightCost

ipra_subst weightClock [RawCharacterPrecision.subst_cutoffClock]
ipra_subst cofinalWeightSample [RawCharacterPrecision.subst_cofinalSample]
ipra_subst cofinalWeightCost [RawCharacterPrecision.subst_cofinalCost]

/-- All three precisions vary with their own geometric cutoff index.
Refining the earlier weight is paid at the earlier cutoff. -/
theorem growing_weight_cauchy (t s q ordinal a b tpos tneg den R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hStart : Γ ⊢[PRAAx] le R (q*dyadic t)) :
    Γ ⊢[PRAAx] distanceBounded
      (cofinalWeightSample (t+s) q ordinal a b tpos tneg den)
      (cofinalWeightSample t q ordinal a b tpos tneg den) (cofinalWeightCost q R) (unit t) := by
  let K := weightClock q t
  let K' := weightClock q (t+s)
  let p := cutoffClock q t
  let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
  let N := q*dyadic t
  have ht := le_add_right (Γ := Γ) t s
  have hK : Γ ⊢[PRAAx] le K K' := add_le_add₂ (RawCharacterPrecision.cutoff_clock_mono q ht) ht
  have early := same_cutoff_weight N q ordinal c K K' p a b tpos tneg den hq hi hb hd hK
  have work : Γ ⊢[PRAAx] le (N*unit t) (unit K) :=
    le_trans (cutoff_work q t) (GaussianExponentialReference.unit_monotone (le_add_right p t))
  have pay : Γ ⊢[PRAAx] le ((N*rowWeightCost)*unit t) (rowWeightCost*unit K) :=
    le_congr (by dsimp only [N]; ipra_ring) (.eqRefl _) (mul_le_mul_left rowWeightCost work)
  exact GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _
    (unit_positive t) (cofinal_sample_cauchy t s q ordinal K' a b tpos tneg den R hq hi hb hab hd hR hStart)
    (GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
      (unit_positive K) (unit_positive t) pay early)

/-- Error of the original raw sample at stride-spaced stages, including
the growing integer root-weight precision. -/
def stridedWeightCost (q R stride : PTm n) : PTm n :=
  (two*RawCharacterCofinalTail.geometricCost q R (two*stride)+RawCharacterPrecision.rowCost)+rowWeightCost

ipra_subst stridedWeightCost [RawCharacterCofinalTail.subst_geometricCost,
  RawCharacterPrecision.subst_rowCost,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem growing_weight_cauchy_strided (t s q ordinal a b tpos tneg den R stride : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b ((two*stride)*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hs : Γ ⊢[PRAAx] le one stride) (hStart : Γ ⊢[PRAAx] le R (q*dyadic (stride*t))) :
    Γ ⊢[PRAAx] distanceBounded
      (cofinalWeightSample (stride*(t+s)) q ordinal a b tpos tneg den)
      (cofinalWeightSample (stride*t) q ordinal a b tpos tneg den) (stridedWeightCost q R stride) (unit t) := by
  let m := stride*t
  let m' := stride*(t+s)
  let K := weightClock q m
  let K' := weightClock q m'
  let p := cutoffClock q m
  let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
  let N := q*dyadic m
  have hm : Γ ⊢[PRAAx] le m m' := mul_le_mul_left stride (le_add_right t s)
  have hK : Γ ⊢[PRAAx] le K K' := add_le_add₂ (RawCharacterPrecision.cutoff_clock_mono q hm) hm
  have early := same_cutoff_weight N q ordinal c K K' p a b tpos tneg den hq hi hb hd hK
  have ht : Γ ⊢[PRAAx] le t m := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right t hs)
  have rowBudget : Γ ⊢[PRAAx] le (N*unit t) (unit p) :=
    le_trans (mul_le_mul_left N (GaussianExponentialReference.unit_monotone ht)) (cutoff_work q m)
  have work : Γ ⊢[PRAAx] le (N*unit t) (unit K) :=
    le_trans rowBudget (GaussianExponentialReference.unit_monotone (le_add_right p m))
  have pay : Γ ⊢[PRAAx] le ((N*rowWeightCost)*unit t) (rowWeightCost*unit K) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left rowWeightCost work)
  exact GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _
    (unit_positive t)
    (RawCharacterPrecision.cofinal_sample_cauchy_strided t s q ordinal K' a b tpos tneg den R stride
      hq hi hb hab hd hR hs hStart)
    (GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
      (unit_positive K) (unit_positive t) pay early)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterWeightPrecision
