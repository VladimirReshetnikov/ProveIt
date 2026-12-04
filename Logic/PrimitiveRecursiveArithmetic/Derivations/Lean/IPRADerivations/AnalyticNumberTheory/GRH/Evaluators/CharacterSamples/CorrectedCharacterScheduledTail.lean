import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.CorrectedCharacterWeightedTail
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedCharacterDyadicCycle

/-! # Literal retained weighted tails at an independent root sampling clock -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CorrectedCharacterScheduledTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open RetainedCharacterDyadicCycle (cycleSamplePrecision cycle_dyadic cycle_dyadic_at_sample)
open RetainedCharacterCycle (cycleSum)
open CharacterMeanZeroTable (rowBody row_body_at correctedTable subst_correctedTable correctedTable_entry_distance)
open NonprincipalExponentCoefficient (valueTable subst_valueTable)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_same)
open GaussianRationalMetric (bounded qsub distanceBounded subst_bounded)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianPeriodicSums (periodicBody periodic_body_at)
open ComplexQuarticAbel (productBody phaseBody)
open ComplexQuarticVariation (weightedPhase weighted_phase_bound)
open CorrectedCharacterWeightedTail (body characterBody weightBody finiteValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiplying the cycle denominator by the modulus retains its full
bound while exposing the extra division in the per-entry correction. -/
def correctionDenominator (q u : PTm n) : PTm n := q*unit u

ipra_subst correctionDenominator [subst_unit]

theorem correction_denominator_positive (q u : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (correctionDenominator q u) :=
  positive_product _ _ hq (unit_positive u)

theorem literal_cycle_correction_bound (q ordinal u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q)) :
    let T := entry (block q) ordinal
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) (cycleSamplePrecision q u))
      (q*one) (correctionDenominator q u) := by
  exact bounded_radius_mono _ _ _ _ _ (unit_positive u) (correction_denominator_positive q u hq)
    (le_of_eq_add (d := zero) (by unfold correctionDenominator; ipra_ring))
    (cycle_dyadic_at_sample q ordinal u (Common.pos_of_one_le hq) hi)

/-- The checked corrected cutoff bound with the actual retained table
and the exact modulus-dependent root precision. -/
theorem literal_retained_window_geometric (J L q ordinal u K p a b tpos tneg den R d t S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hOrdinal : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (d*t)) (q*J))
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (d*t))) (hP : Γ ⊢[PRAAx] le (d*t) p) :
    let T := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    let cap := two*(q*(pw (num 3) (num 8)+one))
    Γ ⊢[PRAAx] bounded
      (qsub (finiteValue (q*J+q*L) (sndT T) q (fstT T) c K p a b tpos tneg den)
        (finiteValue (q*J) (sndT T) q (fstT T) c K p a b tpos tneg den))
      (cap*(num 3+S*(num 9*R+two))) (unit t) :=
  CorrectedCharacterWeightedTail.retained_aligned_window_geometric J L q ordinal
    (cycleSamplePrecision q u) K p a b tpos tneg den R d t one (correctionDenominator q u) S
    hq hOrdinal (correction_denominator_positive q u hq)
    (correction_denominator_positive q u hq) (literal_cycle_correction_bound q ordinal u hq hOrdinal)
    hb hab hd hR hRs ht hL hP

/-- The checked corrected cutoff bound with the actual retained table
and the exact modulus-dependent root precision. -/
theorem literal_retained_window_dyadic (J L q ordinal u K p a b tpos tneg den R t S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hOrdinal : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (two*t)) (q*J))
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (two*t))) (hP : Γ ⊢[PRAAx] le (two*t) p) :
    let T := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    let cap := two*(q*(pw (num 3) (num 8)+one))
    Γ ⊢[PRAAx] bounded
      (qsub (finiteValue (q*J+q*L) (sndT T) q (fstT T) c K p a b tpos tneg den)
        (finiteValue (q*J) (sndT T) q (fstT T) c K p a b tpos tneg den))
      (cap*(num 3+S*(num 9*R+two))) (unit t) :=
  literal_retained_window_geometric J L q ordinal u K p a b tpos tneg den R two t S
    hq hOrdinal hb hab hd hR hRs ht hL hP

def tableData (T q K p a b tpos tneg den : PTm n) : PTm n :=
  pairT (pairT q T) (ComplexQuarticEvaluator.data K p zero a b tpos tneg den)

ipra_subst tableData [ComplexQuarticEvaluator.subst_data]

/-- Same root, weight, and phase clocks as the corrected evaluator.
The source table here is the original literal sampled character table. -/
def rawFiniteValue (N C q h c K p a b tpos tneg den : PTm n) : PTm n :=
  sum body N (tableData (valueTable C q h c) q K p a b tpos tneg den)

ipra_subst rawFiniteValue [subst_valueTable]

theorem body_at (T q K p a b tpos tneg den i : PTm n) : Γ ⊢[PRAAx]
    inst2 body i (tableData T q K p a b tpos tneg den) ≐
      qmul (entry T (rem (succ i) q)) (weightedPhase K p a b tpos tneg den (succ i)) := by
  let G := ComplexQuarticEvaluator.data K p zero a b tpos tneg den
  let x := tableData T q K p a b tpos tneg den
  have hc : Γ ⊢[PRAAx] inst2 characterBody i x ≐ inst2 rowBody (rem (succ i) q) T := by
    change Γ ⊢[PRAAx] Syn.subst ![i,x] characterBody ≐ _
    simp only [characterBody, subst_inst2, ConciseIPRA.PTm.subst_succ, subst_fstT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (congrInst2 (periodicBody rowBody) (.eqRefl (succ i)) (fst_pair (pairT q T) G)).eqTrans
      (periodic_body_at rowBody q (succ i) T)
  have hg : Γ ⊢[PRAAx] inst2 weightBody i x ≐ weightedPhase K p a b tpos tneg den (succ i) := by
    change Γ ⊢[PRAAx] Syn.subst ![i,x] weightBody ≐ _
    simp only [weightBody, subst_inst2, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (congrInst2 phaseBody (.eqRefl i) (snd_pair (pairT q T) G)).eqTrans
      (ComplexQuarticShellTail.phase_at i K p zero a b tpos tneg den)
  rw [row_body_at] at hc
  change Γ ⊢[PRAAx] Syn.subst ![i,x] body ≐ _
  simp only [body, productBody, GaussianRationalHorner.subst_qmul]
  exact GaussianRationalSyntheticDivision.qmul_congr hc hg

theorem weight_bounded_three (K p a b tpos tneg den i : PTm n)
    (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den (succ i)) (num 3) one :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
    (le_congr (Common.mul_one_right (num 3*rootWeight K a b (succ i))).eqSymm (.eqRefl _) (mul_le_mul_left (num 3) (rw_le K a b (succ i))))
    (weighted_phase_bound K p a b tpos tneg den (succ i) (.andI (Common.one_le_succ i) hd))

theorem weighted_window_correction (start N C q h c K p a b tpos tneg den A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] le one den)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h c) (q*A) D) :
    let x := tableData (correctedTable C q h c) q K p a b tpos tneg den
    let y := tableData (valueTable C q h c) q K p a b tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (sum (offB body) N (pairT start x)) (sum (offB body) N (pairT start y))
      (N*(num 3*A)) D := by
  let x := tableData (correctedTable C q h c) q K p a b tpos tneg den
  let y := tableData (valueTable C q h c) q K p a b tpos tneg den
  refine GaussianRationalRiemannRefinement.sum_distance (offB body) (offB body) N (pairT start x) (pairT start y) (num 3*A) D hD (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let s (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := s start+var 0
  let d := rem (succ i) (s q)
  let T := correctedTable (s C) (s q) (s h) (s c)
  let V := valueTable (s C) (s q) (s h) (s c)
  let W := weightedPhase (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) (succ i)
  have hqs : Δ ⊢[PRAAx] le one (s q) := (Order.shift_one_le hq).wk
  have hDs : Δ ⊢[PRAAx] le one (s D) := (Order.shift_one_le hD).wk
  have hc : Δ ⊢[PRAAx] bounded (cycleSum (s C) (s q) (s h) (s c)) (s q*s A) (s D) := by
    simpa only [Δ, Fm.shift, Syn.shift, s, subst_bounded, cycleSum, GaussianRationalFiniteSum.subst_sum,
      subst_valueTable, PTm.subst_mul] using hCycle.shift.wk
  have hd' := Multiplicative.rem_lt' (Common.pos_of_one_le hqs) (succ i)
  have error := correctedTable_entry_distance (s C) (s q) (s h) (s c) d (s A) (s D) hqs hDs hd' hc
  have wcap : Δ ⊢[PRAAx] bounded W (num 3) one :=
    weight_bounded_three (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) i (Order.shift_one_le hd).wk
  have prod := GaussianRationalRoundedPower.distance_mul_left_one hDs wcap error
  have eqT := (GaussianRationalFiniteProduct.offset_at (Γ := Δ) body (s start) (var 0)
      (tableData T (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den))).eqTrans
    ((body_at (Γ := Δ) T (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) i).eqTrans
    (GaussianRationalPowerAlgebra.qmul_commutative (entry T d) W))
  have eqV := (GaussianRationalFiniteProduct.offset_at (Γ := Δ) body (s start) (var 0)
      (tableData V (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den))).eqTrans
    ((body_at (Γ := Δ) V (s q) (s K) (s p) (s a) (s b) (s tpos) (s tneg) (s den) i).eqTrans
    (GaussianRationalPowerAlgebra.qmul_commutative (entry V d) W))
  simpa only [Δ, x, y, Syn.shift, s, T, V, i, subst_pairT, subst_tableData, subst_correctedTable, subst_valueTable,
    PTm.subst_mul, PTm.subst_num] using distance_congr eqT.eqSymm eqV.eqSymm (.eqRefl _) (.eqRefl _) prod

private theorem weighted_difference (start N x : PTm n) : Γ ⊢[PRAAx]
    qsub (sum body (start+N) x) (sum body start x) ≐ sum (offB body) N (pairT start x) :=
  (GaussianRationalSyntheticDivision.qsub_congr
    (GaussianRationalMatrixFiniteSums.sum_split body start N x) (.eqRefl _)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel _ _ (GaussianRationalFiniteSum.sum_canonical _ _ _))

private theorem weighted_window_zero_start (N x : PTm n) : Γ ⊢[PRAAx]
    sum body N x ≐ sum (offB body) N (pairT zero x) := by
  refine (GaussianRationalReconstruction.qsub_zero_right _ (GaussianRationalFiniteSum.sum_canonical _ _ _)).eqSymm.eqTrans ?_
  exact (GaussianRationalSyntheticDivision.qsub_congr
    (GaussianRationalFiniteSum.sum_index_congr body (zero_add N).eqSymm (.eqRefl _))
    (GaussianRationalFiniteSum.sum_zero body x).eqSymm).eqTrans (weighted_difference zero N x)

/-- Comparing the two actual finite prefixes costs only the modulus-divided
mean correction times a common bound on the sampled phase weights. -/
theorem corrected_raw_prefix_distance (N C q h c K p a b tpos tneg den A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] le one den)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h c) (q*A) D) :
    Γ ⊢[PRAAx] distanceBounded
      (finiteValue N C q h c K p a b tpos tneg den)
      (rawFiniteValue N C q h c K p a b tpos tneg den) (N*(num 3*A)) D :=
  distance_congr (weighted_window_zero_start N _).eqSymm (weighted_window_zero_start N _).eqSymm
    (.eqRefl _) (.eqRefl _)
    (weighted_window_correction zero N C q h c K p a b tpos tneg den A D hq hD hd hCycle)

/-- The cutoff comparison pays for the number of terms in the window,
independently of its starting point. -/
theorem corrected_raw_cutoff_distance (start N C q h c K p a b tpos tneg den A D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hd : Γ ⊢[PRAAx] le one den)
    (hCycle : Γ ⊢[PRAAx] bounded (cycleSum C q h c) (q*A) D) :
    Γ ⊢[PRAAx] distanceBounded
      (qsub (finiteValue (start+N) C q h c K p a b tpos tneg den)
        (finiteValue start C q h c K p a b tpos tneg den))
      (qsub (rawFiniteValue (start+N) C q h c K p a b tpos tneg den)
        (rawFiniteValue start C q h c K p a b tpos tneg den)) (N*(num 3*A)) D :=
  distance_congr (weighted_difference start N _).eqSymm (weighted_difference start N _).eqSymm
    (.eqRefl _) (.eqRefl _)
    (weighted_window_correction start N C q h c K p a b tpos tneg den A D hq hD hd hCycle)

/-- On the actual retained packet the uniform correction radius is paid by
the explicit modulus-wide root precision alone. -/
theorem literal_corrected_raw_prefix_distance (N q ordinal u K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hOrdinal : Γ ⊢[PRAAx] lt ordinal (count q))
    (hd : Γ ⊢[PRAAx] le one den) :
    let T := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    Γ ⊢[PRAAx] distanceBounded
      (finiteValue N (sndT T) q (fstT T) c K p a b tpos tneg den)
      (rawFiniteValue N (sndT T) q (fstT T) c K p a b tpos tneg den)
      (num 3*N) (correctionDenominator q u) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (corrected_raw_prefix_distance N (sndT (entry (block q) ordinal)) q (fstT (entry (block q) ordinal))
      (cycleSamplePrecision q u) K p a b tpos tneg den one (correctionDenominator q u) hq
      (correction_denominator_positive q u hq) hd (literal_cycle_correction_bound q ordinal u hq hOrdinal))

theorem literal_corrected_raw_cutoff_distance (start N q ordinal u K p a b tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hOrdinal : Γ ⊢[PRAAx] lt ordinal (count q))
    (hd : Γ ⊢[PRAAx] le one den) :
    let T := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    Γ ⊢[PRAAx] distanceBounded
      (qsub (finiteValue (start+N) (sndT T) q (fstT T) c K p a b tpos tneg den)
        (finiteValue start (sndT T) q (fstT T) c K p a b tpos tneg den))
      (qsub (rawFiniteValue (start+N) (sndT T) q (fstT T) c K p a b tpos tneg den)
        (rawFiniteValue start (sndT T) q (fstT T) c K p a b tpos tneg den))
      (num 3*N) (correctionDenominator q u) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (corrected_raw_cutoff_distance start N (sndT (entry (block q) ordinal)) q (fstT (entry (block q) ordinal))
      (cycleSamplePrecision q u) K p a b tpos tneg den one (correctionDenominator q u) hq
      (correction_denominator_positive q u hq) hd (literal_cycle_correction_bound q ordinal u hq hOrdinal))

set_option maxHeartbeats 300000 in
/-- The raw literal evaluator inherits the geometric band estimate at any literal
root clock above the floor for the band scale and dyadic decay. -/
theorem literal_raw_window_geometric_at_clock (J L q ordinal c u K p a b tpos tneg den R d t S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hOrdinal : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (d*t)) (q*J))
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (d*t))) (hP : Γ ⊢[PRAAx] le (d*t) p)
    (hClock : Γ ⊢[PRAAx] le ((d+one)*t) u)
    (hRoot : Γ ⊢[PRAAx] le (cycleSamplePrecision q u) c) :
    let T := entry (block q) ordinal
    let cap := two*(q*(pw (num 3) (num 8)+one))
    Γ ⊢[PRAAx] bounded
      (qsub (rawFiniteValue (q*J+q*L) (sndT T) q (fstT T) c K p a b tpos tneg den)
        (rawFiniteValue (q*J) (sndT T) q (fstT T) c K p a b tpos tneg den))
      (cap*(num 3+S*(num 9*R+two))+num 3*S) (unit t) := by
  dsimp only
  let F := correctionDenominator q u
  let z := GaussianRationalHorner.qzero (n := n)
  have hF := correction_denominator_positive q u hq
  have hT := unit_positive (Γ := Γ) t
  have hpow : Γ ⊢[PRAAx] unit (d*t)*unit t ≐ unit ((d+one)*t) :=
    (pw_add two (d*t) t).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have hPowLe : Γ ⊢[PRAAx] le (unit (d*t)*unit t) (unit u) :=
    le_congr hpow.eqSymm (.eqRefl _) (GaussianExponentialReference.unit_monotone hClock)
  have strong : Γ ⊢[PRAAx] le ((num 3*(q*L))*unit t) ((num 3*S)*F) := by
    have hQN : Γ ⊢[PRAAx] le (unit u) F :=
      le_congr (one_mul (unit u)) (.eqRefl _) (mul_le_mul_right (unit u) hq)
    exact le_trans (le_congr (by ipra_ring) (by ipra_ring)
      (Common.mul_le_mul (le_refl (num 3)) (mul_le_mul_right (unit t) hL)))
      (mul_le_mul_left (num 3*S) (le_trans hPowLe hQN))
  let T := entry (block q) ordinal
  have hCycle : Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) c) (q*one) F :=
    bounded_radius_mono _ _ _ _ _ (unit_positive u) hF
      (le_of_eq_add (d := zero) (by dsimp only [F]; unfold correctionDenominator; ipra_ring))
      (cycle_dyadic q ordinal c u (Common.pos_of_one_le hq) hOrdinal hRoot)
  have correction := corrected_raw_cutoff_distance (q*J) (q*L) (sndT T) q (fstT T) c
    K p a b tpos tneg den one F hq hF hd hCycle
  have er := GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ hF hT strong
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) correction)
  have norm := CorrectedCharacterWeightedTail.retained_aligned_window_geometric J L q ordinal c
    K p a b tpos tneg den R d t one F S hq hOrdinal hF hF hCycle
    hb hab hd hR hRs ht hL hP
  have dc := (GaussianReconstructionRoots.distance_zero_iff _ _ _ hT).iffMpr norm
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ hT).iffMp
    (distance_congr (.eqRefl _) (.eqRefl _) (add_comm _ _) (.eqRefl _)
      (GaussianRationalDistanceOrder.distance_triangle_same _ _ z _ _ _ hT
        (GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ hT er) dc))

set_option maxHeartbeats 300000 in
/-- The raw literal evaluator inherits the geometric band estimate at a common
root clock covering both the band scale and the requested dyadic decay. -/
theorem literal_raw_window_geometric (J L q ordinal u K p a b tpos tneg den R d t S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hOrdinal : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (d*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (d*t)) (q*J))
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (d*t))) (hP : Γ ⊢[PRAAx] le (d*t) p)
    (hClock : Γ ⊢[PRAAx] le ((d+one)*t) u) :
    let T := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    let cap := two*(q*(pw (num 3) (num 8)+one))
    Γ ⊢[PRAAx] bounded
      (qsub (rawFiniteValue (q*J+q*L) (sndT T) q (fstT T) c K p a b tpos tneg den)
        (rawFiniteValue (q*J) (sndT T) q (fstT T) c K p a b tpos tneg den))
      (cap*(num 3+S*(num 9*R+two))+num 3*S) (unit t) :=
  literal_raw_window_geometric_at_clock J L q ordinal (cycleSamplePrecision q u) u K p a b tpos tneg den R d t S
    hq hOrdinal hb hab hd hR hRs ht hL hP hClock (le_refl _)

set_option maxHeartbeats 300000 in
/-- The raw literal evaluator inherits the dyadic band estimate at a common
root clock that pays three times the band exponent. -/
theorem literal_raw_window_dyadic (J L q ordinal u K p a b tpos tneg den R t S : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hOrdinal : Γ ⊢[PRAAx] lt ordinal (count q))
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (q*J)) (ht : Γ ⊢[PRAAx] le (unit (two*t)) (q*J))
    (hL : Γ ⊢[PRAAx] le (q*L) (S*unit (two*t))) (hP : Γ ⊢[PRAAx] le (two*t) p)
    (hClock : Γ ⊢[PRAAx] le (num 3*t) u) :
    let T := entry (block q) ordinal
    let c := cycleSamplePrecision q u
    let cap := two*(q*(pw (num 3) (num 8)+one))
    Γ ⊢[PRAAx] bounded
      (qsub (rawFiniteValue (q*J+q*L) (sndT T) q (fstT T) c K p a b tpos tneg den)
        (rawFiniteValue (q*J) (sndT T) q (fstT T) c K p a b tpos tneg den))
      (cap*(num 3+S*(num 9*R+two))+num 3*S) (unit t) :=
  literal_raw_window_geometric J L q ordinal u K p a b tpos tneg den R two t S
    hq hOrdinal hb hab hd hR hRs ht hL hP (le_congr (by ipra_ring) (.eqRefl _) hClock)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CorrectedCharacterScheduledTail
