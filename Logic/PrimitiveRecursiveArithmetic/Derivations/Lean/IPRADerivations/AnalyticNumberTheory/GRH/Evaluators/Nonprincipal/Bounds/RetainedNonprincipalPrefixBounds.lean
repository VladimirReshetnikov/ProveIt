import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.CorrectedCharacterScheduledTail
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerScheduledUnit

/-! # Short prefixes of the original mean-zero character evaluator -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalPrefixBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CharacterMeanZeroTable
  (correctedTable correctedTable_entry corrected_cycle_zero cycleMean_bounded rowBody)
open GaussianAbelVariation (prefixRadius)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_same)
open GaussianPeriodicSums
  (periodicBody periodicPrefix periodicWindow periodic_window_body_at periodic_split
    rowRadius row_radius_at whole_window_zero window_eq_prefix_difference)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalSyntheticDivision (qsub_congr reverse_difference)
open GeneratedExponentTables (block count subst_block subst_count)
open RetainedCharacterDyadicCycle (cycleSamplePrecision cycle_dyadic_at_sample subst_cycleSamplePrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem window_length_bound (f : PTm 2) (A N q x R D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hRows : Γ ⊢[PRAAx] rowRadius f q x R D) :
    Γ ⊢[PRAAx] bounded (periodicWindow f A N q x) (N*R) D := by
  let F := offB (periodicBody f)
  let X := pairT A (pairT q x)
  have hb : Γ ⊢[PRAAx] GaussianRationalRiemannRefinement.termsDistance F (qzero : PTm 2) N X X R D := by
    refine .allI (.impI ?_)
    let s (v : PTm n) := Syn.shift v
    let Δ := lt (var 0) (s N) :: Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    have hrs : Δ ⊢[PRAAx] rowRadius f (s q) (s x) (s R) (s D) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,GaussianPeriodicSums.subst_rowRadius] using hRows.shift.wk
    have hi := AnalyticNumberTheory.Multiplicative.rem_lt' (Γ := Δ)
      (Common.pos_of_one_le (Order.shift_one_le hq).wk) (s A+i)
    have h := row_radius_at f _ _ _ _ _ hrs hi
    have row := bound_congr (periodic_window_body_at f (s A) (s q) i (s x)).eqSymm (.eqRefl _) (.eqRefl _) h
    have d := (GaussianReconstructionRoots.distance_zero_iff (Γ := Δ) _ _ _ (Order.shift_one_le hD).wk).iffMpr row
    simpa only [Δ,F,X,s,Syn.shift,subst_pairT,inst2,GaussianRationalHorner.subst_qzero] using d
  have h := GaussianRationalRiemannRefinement.sum_distance F _ N X X R D hD hb
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ hD).iffMp
    (GaussianRationalDistanceOrder.distance_congr (.eqRefl _)
      (GaussianRationalFubini.zero_body_sum N X) (.eqRefl _) (.eqRefl _) h)

private theorem prefix_after_periods (f : PTm 2) (A L q x : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hZero : Γ ⊢[PRAAx] sum f q x ≐ qzero) :
    Γ ⊢[PRAAx] periodicPrefix f (A+q*L) q x ≐ periodicPrefix f A q x := by
  have e := GaussianRationalSyntheticDivision.qadd_congr (.eqRefl (periodicPrefix f A q x))
    (whole_window_zero f A L q x hq hZero)
  exact (periodic_split f A (q*L) q x).eqTrans
    (e.eqTrans (GaussianReciprocalHorner.qadd_zero_right _ (sum_canonical _ _ _)))

/-- Whole periods cancel and the remaining sum is bounded by the shorter
of the two complementary arcs. -/
theorem half_period_window (f : PTm 2) (A N q x R D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hZero : Γ ⊢[PRAAx] sum f q x ≐ qzero)
    (hRows : Γ ⊢[PRAAx] rowRadius f q x R D) :
    Γ ⊢[PRAAx] bounded (periodicWindow f A N q x) (quo q two*R) D := by
  let r := rem N q
  let L := quo N q
  let m := quo q two
  let c := monus q r
  have hDiv := div_mod_at (x := N) (Common.pos_of_one_le hq)
  have hr : Γ ⊢[PRAAx] le r q := le_of_lt hDiv.andE₂
  have exactLength : Γ ⊢[PRAAx] A+N ≐ A+r+q*L :=
    (congrAdd (.eqRefl A) hDiv.andE₁).eqTrans (by ipra_ring)
  have trim := (sum_index_congr (periodicBody f) exactLength (.eqRefl (pairT q x))).eqTrans
    (prefix_after_periods f (A+r) L q x hq hZero)
  have e := (window_eq_prefix_difference f A N q x).eqSymm.eqTrans
    ((qsub_congr trim (.eqRefl _)).eqTrans (window_eq_prefix_difference f A r q x))
  apply bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
  refine .orE (lt_or_le m r) ?_ ?_
  · let Δ := lt m r :: Γ
    have hTwo : Δ ⊢[PRAAx] two ≐ succ one := .eqRefl _
    have hHalf := div_mod_at (x := q) hTwo
    have hSum : Δ ⊢[PRAAx] le q (r+m) := by
      have hi := (Prf.hyp0 : Δ ⊢[PRAAx] lt m r)
      have hj := Order.le_of_lt_succ hHalf.andE₂
      have h := add_le_add_right m (add_le_add₂ hj hi)
      have hEq : Δ ⊢[PRAAx] rem q two + succ m + m ≐ (two*m+rem q two)+one := by ipra_ring
      exact le_of_add_le_add_right
        (le_congr (hEq.eqTrans (congrAdd hHalf.andE₁.eqSymm (.eqRefl one))) (by ipra_ring) h)
    have hc : Δ ⊢[PRAAx] le c m := Order.monus_le_of_le_add hSum
    have period := prefix_after_periods (Γ := Δ) f A one q x hq.wk hZero.wk
    have endEq : Δ ⊢[PRAAx] (A+r)+c ≐ A+q :=
      (add_assoc A r c).eqTrans (congrAdd (.eqRefl A) (eq_add_of_le hr.wk).eqSymm)
    have endPeriod := (sum_index_congr (periodicBody f) (endEq.eqTrans
      (congrAdd (.eqRefl _) (Common.mul_one_right q).eqSymm)) (.eqRefl (pairT q x))).eqTrans period
    let P := periodicPrefix f A q x
    let Q := periodicPrefix f (A+r) q x
    let V := periodicWindow f (A+r) c q x
    have read : Δ ⊢[PRAAx] V ≐ GaussianRationalMetric.qsub P Q :=
      (window_eq_prefix_difference f (A+r) c q x).eqSymm.eqTrans (qsub_congr endPeriod (.eqRefl Q))
    have hShort := bounded_radius_mono_same hD.wk (mul_le_mul_right R hc)
      (window_length_bound f (A+r) c q x R D hq.wk hD.wk hRows.wk)
    have hBack := bounded_negative _ _ _ hD.wk (bound_congr read (.eqRefl _) (.eqRefl _) hShort)
    exact bound_congr ((reverse_difference P Q).eqSymm.eqTrans (window_eq_prefix_difference f A r q x))
      (.eqRefl _) (.eqRefl _) hBack
  · exact bounded_radius_mono_same hD.wk (mul_le_mul_right R Prf.hyp0)
      (window_length_bound f A r q x R D hq.wk hD.wk hRows.wk)

private theorem corrected_entry (q ordinal u i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u) (hi : Γ ⊢[PRAAx] lt i q) :
    let T := entry (block q) ordinal
    let k := cycleSamplePrecision q u
    Γ ⊢[PRAAx] bounded (entry (correctedTable (sndT T) q (fstT T) k) i) (num 33) (num 32) := by
  intro T k
  let C := sndT T
  let h := fstT T
  have hc : Γ ⊢[PRAAx] le (num 552) k := by
    have grow : Γ ⊢[PRAAx] le u (RetainedCharacterDyadicCycle.cyclePrecision q u) :=
      le_add_left u _
    have total := add_le_add_right (num 526) (le_trans hu grow)
    exact le_congr (by ipra_ring) (.eqRefl k) total
  have rt : Γ ⊢[PRAAx] rem i q ≐ i :=
    AnalyticNumberTheory.Multiplicative.rem_eq' (Common.pos_of_one_le hq)
      (by ipra_ring : Γ ⊢[PRAAx] i ≐ q*zero+i) hi
  have read : Γ ⊢[PRAAx] ChangedLevelCharacterSamples.sample q ordinal k i ≐
      NonprincipalExponentCoefficient.valueRow C h k i := by
    unfold ChangedLevelCharacterSamples.sample
    ipra_congr (NonprincipalExponentCoefficient.valueRow (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl C,.eqRefl h,.eqRefl k,rt] using [NonprincipalExponentCoefficient.subst_valueRow]
  have raw := bound_congr read (.eqRefl _) (.eqRefl _)
    (LocalEulerScheduledUnit.sample_unit_reserve q ordinal k i (Common.pos_of_one_le hq) ho hc)
  have hu6 : Γ ⊢[PRAAx] le (num 6) u := le_trans (le_of_eq_add (d := num 20) (by ipra_ring)) hu
  have u64 : Γ ⊢[PRAAx] le (num 64) (unit u) :=
    le_congr (pw_numeral 2 6) (.eqRefl _) (GaussianExponentialReference.unit_monotone hu6)
  have hu64 := le_trans u64 (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit u) hq))
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have scale := positive_product _ _ hq (unit_positive u)
  have mean := bounded_radius_mono _ _ _ _ (num 64) scale h64
    (le_congr (one_mul _).eqSymm (one_mul _).eqSymm hu64)
    (cycleMean_bounded C q h k one (unit u) hq (unit_positive u)
      (cycle_dyadic_at_sample q ordinal u (Common.pos_of_one_le hq) ho))
  have hBound := GaussianMonicResidualRadius.bounded_difference_same_den _ _ _ _ _ h64 raw mean
  have hRow := bound_congr (correctedTable_entry C q h k i hi).eqSymm (.eqRefl _) (.eqRefl _) hBound
  exact bounded_radius_mono _ _ _ _ _ h64 (Common.one_le_succ (num 31))
    (le_of_eq_add (d := zero) (by ipra_ring)) hRow

/-- The exact corrected coefficient table keeps its small row radius at
the original sampler stage whenever that stage is at least 26. -/
theorem corrected_rows (q ordinal u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u) :
    let T := entry (block q) ordinal
    let k := cycleSamplePrecision q u
    Γ ⊢[PRAAx] rowRadius rowBody q (correctedTable (sndT T) q (fstT T) k) (num 33) (num 32) := by
  intro T k
  refine .allI (.impI ?_)
  let s (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (s q) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] lt (s ordinal) (count (s q)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
  have hClock : Δ ⊢[PRAAx] le (num 26) (s u) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hu.shift.wk
  simpa only [Δ,T,k,s,Syn.shift,CharacterMeanZeroTable.row_body_at,CharacterMeanZeroTable.subst_correctedTable,
    subst_sndT,subst_fstT,subst_entry,subst_block,subst_cycleSamplePrecision,PTm.subst_num] using
    corrected_entry (s q) (s ordinal) (s u) (var 0) (Order.shift_one_le hq).wk hs hClock
      (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (s q))

/-- Every consecutive prefix of the actual corrected character fold has
radius at most `(33/32) * floor(q/2)` after the same original row correction. -/
theorem character_prefix_radius (start N q ordinal u K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hu : Γ ⊢[PRAAx] le (num 26) u) :
    let T := entry (block q) ordinal
    let k := cycleSamplePrecision q u
    let X := pairT start (CorrectedCharacterWeightedTail.data (sndT T) q (fstT T) k K p a b tpos tneg den)
    Γ ⊢[PRAAx] prefixRadius (offB CorrectedCharacterWeightedTail.characterBody) N X
      (quo q two*num 33) (num 32) := by
  intro T k X
  refine .allI (.impI ?_)
  let s (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (s N) :: Γ.map Fm.shift
  let P := entry (block (s q)) (s ordinal)
  let c := cycleSamplePrecision (s q) (s u)
  let Z := correctedTable (sndT P) (s q) (fstT P) c
  let i : PTm (n+1) := var 0
  have rows : Δ ⊢[PRAAx] rowRadius rowBody (s q) Z (num 33) (num 32) := by
    simpa only [Δ,T,k,s,P,c,Z,Fm.shift,Syn.shift,GaussianPeriodicSums.subst_rowRadius,subst_sndT,subst_fstT,
      subst_entry,subst_block,subst_cycleSamplePrecision,CharacterMeanZeroTable.subst_correctedTable,
      PTm.subst_num] using (corrected_rows q ordinal u hq ho hu).shift.wk
  have zeroCycle : Δ ⊢[PRAAx] sum rowBody (s q) Z ≐ qzero :=
    corrected_cycle_zero (sndT P) (s q) (fstT P) c (Order.shift_one_le hq).wk
  have h := half_period_window rowBody (succ (s start)) (succ i) (s q) Z (num 33) (num 32)
    (Order.shift_one_le hq).wk (Common.one_le_succ (num 31)) zeroCycle rows
  have e := CorrectedCharacterWeightedTail.character_window (Γ := Δ) (s start) (succ i)
    (sndT P) (s q) (fstT P) c (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den)
  simpa only [Δ,T,k,X,i,s,P,c,Z,Syn.shift,CorrectedCharacterWeightedTail.subst_data,subst_pairT,
    subst_entry,subst_block,subst_cycleSamplePrecision,subst_sndT,subst_fstT,quo,subst_ap2,PTm.subst_mul,
    PTm.subst_num,PTm.subst_succ,PTm.subst_zero] using bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalPrefixBounds
