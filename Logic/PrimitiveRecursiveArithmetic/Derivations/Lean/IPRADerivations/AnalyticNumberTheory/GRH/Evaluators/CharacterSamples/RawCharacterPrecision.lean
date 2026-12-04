import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCofinalTail
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterTablePrecision

/-! # Precision refinement of the original raw weighted character samples -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CharacterMeanZeroTable (rowBody row_body_at)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor productBudget)
open ComplexQuarticVariation (weight weight_bound weightedPhase)
open CorrectedCharacterScheduledTail (tableData subst_tableData body_at weight_bounded_three rawFiniteValue)
open CorrectedCharacterWeightedTail (body)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance term_distance_at)
open GaussianPeriodicSums (rowRadius subst_rowRadius row_radius_at)
open GeneratedExponentTables (block count subst_block subst_count)
open NonprincipalExponentCoefficient (valueTable subst_valueTable)
open RetainedCharacterTablePrecision (retained_table_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem weight_bounded_one (K a b N : PTm n) : Γ ⊢[PRAAx] bounded (weight K a b N) one one :=
  GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le K a b N)) (weight_bound K a b N)

/-- Refining only the literal phase precision preserves its unit rate,
because the same normalized root weight is used at both observations. -/
theorem weighted_phase_later (K p p' a b tpos tneg den N : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hpp' : Γ ⊢[PRAAx] le p p') :
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p' a b tpos tneg den N) (weightedPhase K p a b tpos tneg den N)
      one (unit p) :=
  GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ (unit_positive p)
    (weight_bounded_one K a b N) (ComplexPhase.later_error p p' N tpos tneg den hN hpp')

/-- Common numerator for one weighted row when both clocks are refined. -/
def rowCost : PTm n := productBudget*num 3+pw (num 3) (num 8)*one

ipra_subst rowCost [productBudget, pw, subst_ap2, one, two, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]

/-- The original Gaussian folds at the same arbitrary cutoff compare
directly when both observation clocks are refined. All entries and
phase variables come from the existing evaluator. -/
theorem same_cutoff (N q ordinal c c' K p p' a b tpos tneg den v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hd : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor v) c) (hcc' : Γ ⊢[PRAAx] le c c')
    (hp : Γ ⊢[PRAAx] le v p) (hpp' : Γ ⊢[PRAAx] le p p') :
    let T := entry (block q) ordinal
    Γ ⊢[PRAAx] distanceBounded
      (rawFiniteValue N (sndT T) q (fstT T) c' K p' a b tpos tneg den)
      (rawFiniteValue N (sndT T) q (fstT T) c K p a b tpos tneg den)
      (N*rowCost) (unit v) := by
  let T := entry (block q) ordinal
  let F := valueTable (sndT T) q (fstT T) c'
  let G := valueTable (sndT T) q (fstT T) c
  let x := tableData F q K p' a b tpos tneg den
  let y := tableData G q K p a b tpos tneg den
  have hChar : Γ ⊢[PRAAx] termsDistance rowBody rowBody q F G productBudget (unit v) :=
    retained_table_distance q ordinal c c' v (Common.pos_of_one_le hq) hi hc hcc'
  have hCap : Γ ⊢[PRAAx] rowRadius rowBody q G (pw (num 3) (num 8)) one :=
    CorrectedCharacterAbel.retained_original_radius q ordinal c hq hi
  refine GaussianRationalRiemannRefinement.sum_distance body body N x y rowCost (unit v)
    (unit_positive v) (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let r := rem (succ i) (s q)
  let Ts := entry (block (s q)) (s ordinal)
  let Fs := valueTable (sndT Ts) (s q) (fstT Ts) (s c')
  let Gs := valueTable (sndT Ts) (s q) (fstT Ts) (s c)
  have hChar' : Δ ⊢[PRAAx] termsDistance rowBody rowBody (s q) Fs Gs productBudget (unit (s v)) := by
    simpa only [Δ,Fm.shift,Syn.shift,s,Fs,Gs,F,G,Ts,T,subst_termsDistance,subst_valueTable,subst_block,subst_entry,
      subst_fstT,subst_sndT,productBudget,pw,subst_ap2,PTm.subst_add,PTm.subst_mul,
      PTm.subst_num,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,subst_unit] using hChar.shift.wk
  have hCap' : Δ ⊢[PRAAx] rowRadius rowBody (s q) Gs (pw (num 3) (num 8)) one := by
    simpa only [Δ,Fm.shift,Syn.shift,s,Gs,G,Ts,T,subst_rowRadius,subst_valueTable,subst_block,subst_entry,
      subst_fstT,subst_sndT,pw,subst_ap2,PTm.subst_num,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using hCap.shift.wk
  have hr : Δ ⊢[PRAAx] lt r (s q) :=
    Multiplicative.rem_lt' (Common.pos_of_one_le (Order.shift_one_le hq).wk) (succ i)
  have char := term_distance_at rowBody rowBody _ _ _ _ _ _ hChar' hr
  have cap := row_radius_at rowBody _ _ _ _ _ hCap' hr
  rw [row_body_at, row_body_at] at char
  rw [row_body_at] at cap
  have hD : Δ ⊢[PRAAx] le one (unit (s v)) := unit_positive _
  have phase := weighted_phase_later (Γ := Δ) (s K) (s p) (s p') (s a) (s b) (s tpos) (s tneg) (s den)
    (succ i) (Common.one_le_succ i) (Order.shift_le hpp').wk
  have phase' := distance_radius_mono_den hD (GaussianExponentialReference.unit_monotone (Order.shift_le hp).wk) phase
  have wcap := weight_bounded_three (Γ := Δ) (s K) (s p') (s a) (s b) (s tpos) (s tneg) (s den) i
    (Order.shift_one_le hd).wk
  have prod := GaussianNameArithmetic.product_distance _ _ _ _ _ _ _ _ _ hD char phase' wcap cap
  have result : Δ ⊢[PRAAx] distanceBounded
      (inst2 body i (tableData Fs (s q) (s K) (s p') (s a) (s b) (s tpos) (s tneg) (s den)))
      (inst2 body i (tableData Gs (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den)))
      rowCost (unit (s v)) := by
    unfold rowCost
    exact distance_congr (body_at Fs (s q) (s K) (s p') (s a) (s b) (s tpos) (s tneg) (s den) i).eqSymm
      (body_at Gs (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) i).eqSymm (.eqRefl _) (.eqRefl _) prod
  simpa only [Δ,Syn.shift,s,i,x,y,F,G,T,Fs,Gs,Ts,subst_tableData,subst_valueTable,subst_block,subst_entry,
    subst_fstT,subst_sndT,subst_rowCost,subst_unit] using result

/-- A literal clock that pays for every row at the cutoff `q·4^t`
as well as the phase and root requirements of the geometric shell. -/
def cutoffClock (q t : PTm n) : PTm n := q+num 3*t

ipra_subst cutoffClock

theorem cutoff_clock_mono (q : PTm n) {t r : PTm n} (h : Γ ⊢[PRAAx] le t r) :
    Γ ⊢[PRAAx] le (cutoffClock q t) (cutoffClock q r) :=
  add_le_add_left q (mul_le_mul_left (num 3) h)

private theorem cycle_sample_mono (q : PTm n) {u v : PTm n} (h : Γ ⊢[PRAAx] le u v) :
    Γ ⊢[PRAAx] le (RetainedCharacterDyadicCycle.cycleSamplePrecision q u)
      (RetainedCharacterDyadicCycle.cycleSamplePrecision q v) := by
  unfold RetainedCharacterDyadicCycle.cycleSamplePrecision phasePrecisionFloor RetainedCharacterDyadicCycle.cyclePrecision
  apply add_le_add_right
  exact add_le_add_left _ h

private theorem cycle_sample_floor (q u : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor u) (RetainedCharacterDyadicCycle.cycleSamplePrecision q u) := by
  unfold RetainedCharacterDyadicCycle.cycleSamplePrecision phasePrecisionFloor RetainedCharacterDyadicCycle.cyclePrecision
  exact add_le_add_right (num 526) (le_add_left _ _)

theorem cutoff_work (q t : PTm n) :
    Γ ⊢[PRAAx] le ((q*ComplexQuarticDyadicTail.dyadic t)*unit t) (unit (cutoffClock q t)) := by
  have hq := le_trans (le_succ_self q) (RationalClosure.succ_le_two_pow (Γ := Γ) q)
  have add_first := pw_add (Γ := Γ) two q (two*t)
  have add_last := pw_add (Γ := Γ) two (q+two*t) t
  have right : Γ ⊢[PRAAx] (unit q*unit (two*t))*unit t ≐ unit (cutoffClock q t) :=
    (congrMul add_first.eqSymm (.eqRefl _)).eqTrans (add_last.eqSymm.eqTrans
      (congrAp2 powF (by unfold cutoffClock; ipra_ring) (.eqRefl _)))
  exact le_congr (.eqRefl _) right
    (mul_le_mul_right (unit t) (mul_le_mul_right (unit (two*t)) hq))

/-- The original raw evaluator with the root and phase clocks computed
from its own geometric cutoff index. -/
def cofinalSample (t q ordinal K a b tpos tneg den : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  let p := cutoffClock q t
  rawFiniteValue (q*ComplexQuarticDyadicTail.dyadic t) (sndT T) q (fstT T)
    (RetainedCharacterDyadicCycle.cycleSamplePrecision q p) K p a b tpos tneg den

def cofinalCost (q R : PTm n) : PTm n := two*RawCharacterCofinalTail.cost q R+rowCost

ipra_subst cofinalSample [CorrectedCharacterScheduledTail.subst_rawFiniteValue, subst_block, subst_entry,
  ComplexQuarticDyadicTail.subst_dyadic, RetainedCharacterDyadicCycle.subst_cycleSamplePrecision]
ipra_subst cofinalCost [RawCharacterCofinalTail.subst_cost, two, one, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero]

/-- The later endpoint retains its own original clocks. Only the
comparison at the earlier, fixed cutoff uses a common later clock. -/
theorem cofinal_sample_cauchy (t s q ordinal K a b tpos tneg den R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hStart : Γ ⊢[PRAAx] le R (q*ComplexQuarticDyadicTail.dyadic t)) :
    Γ ⊢[PRAAx] distanceBounded
      (cofinalSample (t+s) q ordinal K a b tpos tneg den)
      (cofinalSample t q ordinal K a b tpos tneg den) (cofinalCost q R) (unit t) := by
  let r := t+s
  let p := cutoffClock q t
  let p' := cutoffClock q r
  let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
  let c' := RetainedCharacterDyadicCycle.cycleSamplePrecision q p'
  let N := q*ComplexQuarticDyadicTail.dyadic t
  have hp : Γ ⊢[PRAAx] le p p' := cutoff_clock_mono q (le_add_right t s)
  have refined := same_cutoff N q ordinal c c' K p p' a b tpos tneg den p hq hi hd
    (cycle_sample_floor q p) (cycle_sample_mono q hp) (le_refl _) hp
  have hU := unit_positive (Γ := Γ) t
  have pay : Γ ⊢[PRAAx] le ((N*rowCost)*unit t) (rowCost*unit p) :=
    le_congr (by dsimp only [N]; ipra_ring) (.eqRefl _) (mul_le_mul_left rowCost (cutoff_work q t))
  have early := GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (unit_positive p) hU pay refined
  have hPt : Γ ⊢[PRAAx] le (two*r) p' :=
    le_trans (mul_le_mul_right r (le_succ_self two)) (le_add_left (num 3*r) q)
  have hCt : Γ ⊢[PRAAx] le (num 3*r) p' := le_add_left (num 3*r) q
  have late := RawCharacterCofinalTail.literal_raw_cofinal t s q ordinal p' K p' a b tpos tneg den R
    hq hi hb hab hd hR hStart hPt hCt
  exact GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _ hU late early

/-- The original raw sample at geometric stage `stride*t` has the
dyadic rate indexed by `t` when `b ≤ (2*stride)*a`. The literal
cutoff, root, and phase clocks of each original stage are used. -/
theorem cofinal_sample_cauchy_strided (t s q ordinal K a b tpos tneg den R stride : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b ((two*stride)*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hs : Γ ⊢[PRAAx] le one stride)
    (hStart : Γ ⊢[PRAAx] le R (q*ComplexQuarticDyadicTail.dyadic (stride*t))) :
    Γ ⊢[PRAAx] distanceBounded
      (cofinalSample (stride*(t+s)) q ordinal K a b tpos tneg den)
      (cofinalSample (stride*t) q ordinal K a b tpos tneg den)
      (two*RawCharacterCofinalTail.geometricCost q R (two*stride)+rowCost) (unit t) := by
  let m := stride*t
  let r := t+s
  let m' := stride*r
  let d := two*stride
  let p := cutoffClock q m
  let p' := cutoffClock q m'
  let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
  let c' := RetainedCharacterDyadicCycle.cycleSamplePrecision q p'
  let N := q*ComplexQuarticDyadicTail.dyadic m
  have hp : Γ ⊢[PRAAx] le p p' := cutoff_clock_mono q (mul_le_mul_left stride (le_add_right t s))
  have refined := same_cutoff N q ordinal c c' K p p' a b tpos tneg den p hq hi hd
    (cycle_sample_floor q p) (cycle_sample_mono q hp) (le_refl _) hp
  have ht : Γ ⊢[PRAAx] le t m := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right t hs)
  have budget : Γ ⊢[PRAAx] le (N*unit t) (unit p) :=
    le_trans (mul_le_mul_left N (GaussianExponentialReference.unit_monotone ht)) (cutoff_work q m)
  have hU := unit_positive (Γ := Γ) t
  have pay : Γ ⊢[PRAAx] le ((N*rowCost)*unit t) (rowCost*unit p) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left rowCost budget)
  have early := GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (unit_positive p) hU pay refined
  have hn : Γ ⊢[PRAAx] le r m' := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right r hs)
  have e (x : PTm n) : Γ ⊢[PRAAx] two*(stride*x) ≐ d*x := by dsimp only [d]; ipra_ring
  have cut (x : PTm n) : Γ ⊢[PRAAx] q*ComplexQuarticDyadicTail.dyadic (stride*x) ≐ q*unit (d*x) :=
    congrMul (.eqRefl q) (congrAp2 powF (e x) (.eqRefl two))
  have hPt : Γ ⊢[PRAAx] le (d*r) p' :=
    le_congr (e r) (.eqRefl _) (le_trans (mul_le_mul_right m' (le_succ_self two)) (le_add_left (num 3*m') q))
  have hCt : Γ ⊢[PRAAx] le ((d+one)*r) p' :=
    le_trans (le_congr (by dsimp only [m',d]; ipra_ring) (by ipra_ring)
      (add_le_add₂ (le_refl (two*m')) hn)) (le_add_left (num 3*m') q)
  have late := RawCharacterCofinalTail.literal_raw_geometric_cofinal t s q ordinal p' K p' a b tpos tneg den R d
    hq hi hb hab hd hR (le_congr (.eqRefl _) (cut t) hStart) hPt hCt
  let packet := entry (block q) ordinal
  let x := tableData (valueTable (sndT packet) q (fstT packet) c') q K p' a b tpos tneg den
  have seek (u : PTm n) := GaussianRationalFiniteSum.sum_index_congr body (cut u).eqSymm (.eqRefl x)
  exact GaussianRationalDistanceOrder.distance_triangle_same _ _ _ _ _ _ hU
    (distance_congr (seek r) (seek t) (.eqRefl _) (.eqRefl _) late) early

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterPrecision
