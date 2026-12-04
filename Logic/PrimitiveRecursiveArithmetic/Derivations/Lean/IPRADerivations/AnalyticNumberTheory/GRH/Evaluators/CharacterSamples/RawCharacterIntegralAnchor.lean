import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.CorrectedCharacterScheduledTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorAnchorFold
import IPRADerivations.Analysis.Gamma.EulerProducts.CanonicalProducts.Tails.GaussianGammaCanonicalTailExponential

/-!
# The original raw character row at a real integral anchor

At denominator one the compiled root weight is the integer quotient.
Its exact remainder pays the dyadic rounding error. The compiled
zero-ordinate phase is literally the Gaussian unit.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterIntegralAnchor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterMeanZeroTable (rowBody row_body_at)
open ComplexLogarithmRemainder (code oneCode zeroCode neg scale normSq)
open ComplexQuarticDyadicTail (dyadic)
open ComplexQuarticVariation (weight weightedPhase)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianFactorBudget (power_positive)
open GaussianPeriodicSums (row_radius_at)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalHorner (canonical_unique ofGaussian
  ofGaussian_canonical ofGaussian_represents positive_product qmul qzero represents_congr
  represents_rescale zero_represents)
open GaussianRationalMetric (bounded distanceBounded qsub_represents)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right qone qzero_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRootAlgebra (equal equal_of_values equal_refl re_scale im_scale re_sub im_sub
  re_neg im_neg re_one im_one re_zero im_zero)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (valueTable)
open RawCharacterPrecision (cutoffClock cutoff_work)
open RawCharacterWeightPrecision (weightClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact reciprocal power multiplying the retained row at
the unshifted integral anchor. -/
def inversePower (a N : PTm n) : PTm n := ofGaussian oneCode (pw N a)

ipra_subst inversePower [ComplexLogarithmRemainder.subst_oneCode,pw,subst_ap2]

/-- At denominator one the original root count is a plain quotient. -/
theorem integral_root_weight (K a N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] rootWeight K a one N ≐ quo (unit K) (pw N a) := by
  let B := pw N a
  let D := unit K
  let j := quo D B
  have pos : Γ ⊢[PRAAx] B ≐ succ (pred B) := Common.pos_of_one_le (power_positive N a hN)
  have time : Γ ⊢[PRAAx] pw two (K*one) ≐ D :=
    congrAp2 powF (Common.mul_one_right K) (.eqRefl _)
  have read (w : PTm n) : Γ ⊢[PRAAx] pw w one * pw N a ≐ B*w :=
    (congrMul (pw_one w) (.eqRefl _)).eqTrans (mul_comm _ _)
  exact rw_unique K a one N (Division.quo_le_self pos)
    (le_congr (read j).eqSymm time.eqSymm (Division.mul_quo_le pos))
    (.impI (le_congr (congrSucc time.wk).eqSymm (read (succ j)).wk.eqSymm
      (Division.lt_mul_succ_quo pos.wk)))

/-- The normalized literal weight differs from the exact reciprocal
power by at most one unit of its actual weight clock. -/
theorem integral_weight_distance (K a N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (weight K a one N) (inversePower a N) one (unit K) := by
  let B := pw N a
  let D := unit K
  let W := rootWeight K a one N
  let R := rem D B
  let E := B*D
  have hB : Γ ⊢[PRAAx] le one B := power_positive N a hN
  have hD : Γ ⊢[PRAAx] le one D := unit_positive K
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hB hD
  have div := div_mod_at (x := D) (Common.pos_of_one_le hB)
  have decomp : Γ ⊢[PRAAx] D ≐ B*W+R :=
    div.andE₁.eqTrans (congrAdd (congrMul (.eqRefl _) (integral_root_weight K a N hN).eqSymm) (.eqRefl _))
  have exactRep := represents_rescale (inversePower a N) oneCode B D (ofGaussian_represents _ _ hB)
  have roundedRep := represents_rescale (weight K a one N) (scale W oneCode) D B (ofGaussian_represents _ _ hD)
  have scaled := represents_congr (.eqRefl _) (equal_refl _) (mul_comm D B) roundedRep
  have raw := qsub_represents (inversePower a N) (weight K a one N) _ _ E hE exactRep scaled
  have value : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub (scale D oneCode) (scale B (scale W oneCode)))
      (scale R oneCode) := by
    apply equal_of_values
    · simp only [re_sub,re_scale,re_one]
      ipra_lc natEq decomp
    · simp only [im_sub,im_scale,im_one]
      ring
  have rep := represents_congr (.eqRefl _) value (.eqRefl _) raw
  have norm : Γ ⊢[PRAAx] normSq (scale R oneCode) ≐ R*R :=
    (ComplexLogarithmRemainder.normSq_scale _ _).eqTrans
      ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_one).eqTrans (Common.mul_one_right _))
  have near := GaussianRationalMetric.bounded_of_same_denominator hE rep
    (le_congr norm.eqSymm (.eqRefl _) (le_refl (R*R)))
  have pay : Γ ⊢[PRAAx] le (R*D) (one*E) :=
    le_congr (.eqRefl _) (one_mul E).eqSymm (mul_le_mul_right D (le_of_lt div.andE₂))
  exact distance_symmetric _ _ _ _ hD (bounded_radius_mono _ _ _ _ _ hE hD pay near)

private theorem phase_coefficient_zero : Γ ⊢[PRAAx] ComplexPhase.coefficient zero zero (one : PTm n) ≐ qzero := by
  have value : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.neg (ComplexPhase.numerator zero zero)) zeroCode := by
    apply equal_of_values
    · simp only [re_neg,ComplexPhase.numerator,ComplexLogarithmRemainder.eval_re_code,re_zero,ZT.toZ_ofNat]
      ipra_simps
      ring
    · simp only [im_neg,ComplexPhase.numerator,ComplexLogarithmRemainder.eval_im_code,im_zero]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact canonical_unique _ _ _ one (GaussianRationalMetric.qnegative_canonical _) qzero_canonical
    (le_refl one) (represents_congr (.eqRefl _) value (.eqRefl _)
      (ComplexPhase.coefficient_represents zero zero one (le_refl one))) (zero_represents _)

private theorem fast_recode_zero : Γ ⊢[PRAAx] GaussianFastValueCut.recode (qzero : PTm n) ≐ qzero :=
  canonical_unique _ _ _ _ (GaussianFastValueCut.recode_canonical _) qzero_canonical
    (GaussianRationalL1.raw_den_positive qzero) (GaussianFastValueCut.recode_represents qzero)
    (GaussianRationalL1.raw_represents qzero)

/-- At zero ordinate the original compiled phase is exactly one,
independently of its log, phase, and exponential clocks. -/
theorem zero_ordinate_phase (p N : PTm n) :
    Γ ⊢[PRAAx] ComplexPhase.sample p N zero zero one ≐ qone := by
  let I := GaussianRadiusExponentialName.index (ComplexPhase.radius N zero zero one) p
  let p' := GaussianRadiusExponentialName.inputPrecision (ComplexPhase.radius N zero zero one) p
  let H := ComplexPhase.logSample (ComplexPhase.logClock p' N zero zero one) N
  let E := GaussianFastValueCut.recode (qmul H (ComplexPhase.coefficient zero zero one))
  have z : Γ ⊢[PRAAx] E ≐ qzero :=
    (GaussianNameArithmetic.recode_congr
      ((qmul_congr (.eqRefl _) phase_coefficient_zero).eqTrans (qmul_zero_right H))).eqTrans
        fast_recode_zero
  exact (ComplexPhase.sample_finite p N zero zero one).eqTrans
    ((GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl (succ I)) z).eqTrans
      (GaussianGammaCanonicalTailExponential.scalar_zero_point I))

theorem weighted_phase_at_anchor (K p a N : PTm n) :
    Γ ⊢[PRAAx] weightedPhase K p a one zero zero one N ≐ weight K a one N :=
  (qmul_congr (.eqRefl _) (zero_ordinate_phase p N)).eqTrans
    (qmul_one_right _ (ofGaussian_canonical _ _ (unit_positive K)))

/-- The original raw row stays within its retained character radius
times the single weight unit at a real integral anchor. -/
theorem anchor_row_distance (T q K p a i R : PTm n)
    (hR : Γ ⊢[PRAAx] bounded (entry T (rem (succ i) q)) R one) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 CorrectedCharacterWeightedTail.body i
        (CorrectedCharacterScheduledTail.tableData T q K p a one zero zero one))
      (qmul (entry T (rem (succ i) q)) (inversePower a (succ i))) R (unit K) := by
  have eq := (CorrectedCharacterScheduledTail.body_at (Γ := Γ) T q K p a one zero zero one i).eqTrans
    (qmul_congr (.eqRefl _) (weighted_phase_at_anchor K p a (succ i)))
  exact distance_congr eq.eqSymm (.eqRefl _) (Common.mul_one_right R) (.eqRefl _)
    (distance_mul_left_one (unit_positive K) hR
      (integral_weight_distance K a (succ i) (Common.one_le_succ i)))

/-- The literal retained table supplies the existing 3^8 character
radius for every row of this real-anchor comparison. -/
theorem retained_anchor_row_distance (q b c K p a i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    let P := entry (block q) b
    let T := valueTable (sndT P) q (fstT P) c
    Γ ⊢[PRAAx] distanceBounded
      (inst2 CorrectedCharacterWeightedTail.body i
        (CorrectedCharacterScheduledTail.tableData T q K p a one zero zero one))
      (qmul (entry T (rem (succ i) q)) (inversePower a (succ i)))
      (pw (num 3) (num 8)) (unit K) := by
  let P := entry (block q) b
  let T := valueTable (sndT P) q (fstT P) c
  let r := rem (succ i) q
  have row : Γ ⊢[PRAAx] bounded (entry T r) (pw (num 3) (num 8)) one := by
    simpa only [row_body_at] using row_radius_at rowBody _ _ _ _ r
      (CorrectedCharacterAbel.retained_original_radius q b c hq hb)
      (rem_lt' (Common.pos_of_one_le hq) (succ i))
  exact anchor_row_distance T q K p a i _ row

/-- The actual growing weight clock pays the geometric cutoff and two
dyadic units of precision in its exponent. -/
theorem growing_weight_clock_payment (q t : PTm n) :
    Γ ⊢[PRAAx] le ((q*dyadic t)*unit (t+t)) (unit (weightClock q t)) := by
  have lower : Γ ⊢[PRAAx] ((q*dyadic t)*unit t)*unit t ≐ (q*dyadic t)*unit (t+t) :=
    (by ipra_ring : Γ ⊢[PRAAx] ((q*dyadic t)*unit t)*unit t ≐ (q*dyadic t)*(unit t*unit t)).eqTrans
      (congrMul (.eqRefl _) (pw_add two t t).eqSymm)
  exact le_congr lower (pw_add two (cutoffClock q t) t).eqSymm
    (mul_le_mul_right (unit t) (cutoff_work q t))

/-- At a common cutoff and root clock, the original raw evaluator
differs from the exact integral anchor fold only by the accumulated
weight rounding error. -/
theorem raw_against_fold (N q b c K p a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    let P := entry (block q) b
    let T := valueTable (sndT P) q (fstT P) c
    Γ ⊢[PRAAx] distanceBounded
      (CorrectedCharacterScheduledTail.rawFiniteValue N (sndT P) q (fstT P) c K p a one zero zero one)
      (RetainedTaylorAnchorFold.fold T N q a)
      (N*pw (num 3) (num 8)) (unit K) := by
  let P := entry (block q) b
  let T := valueTable (sndT P) q (fstT P) c
  let x := CorrectedCharacterScheduledTail.tableData T q K p a one zero zero one
  let y := RetainedTaylorAnchorFold.data T q a
  refine GaussianRationalRiemannRefinement.sum_distance CorrectedCharacterWeightedTail.body
    RetainedTaylorAnchorFold.body N x y (pw (num 3) (num 8)) (unit K) (unit_positive K) (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  have hbs : Δ ⊢[PRAAx] lt (sh b) (count (sh q)) := by
    simpa only [Δ,sh,Syn.shift,Fm.shift,subst_lt,GeneratedExponentTables.subst_count] using hb.shift.wk
  let Ps := entry (block (sh q)) (sh b)
  let Ts := valueTable (sndT Ps) (sh q) (fstT Ps) (sh c)
  have row := retained_anchor_row_distance (Γ := Δ) (sh q) (sh b) (sh c) (sh K) (sh p) (sh a) i
    (Order.shift_one_le hq).wk hbs
  have raw := distance_congr (.eqRefl _)
    (RetainedTaylorAnchorFold.body_at (Γ := Δ) Ts (sh q) (sh a) i).eqSymm (.eqRefl _) (.eqRefl _) row
  simpa only [Δ,i,sh,x,y,T,P,Ts,Ps,Syn.shift,CorrectedCharacterScheduledTail.subst_tableData,
    RetainedTaylorAnchorFold.subst_data,NonprincipalExponentCoefficient.subst_valueTable,
    GeneratedExponentTables.subst_block,LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
    subst_fstT,subst_sndT,GaussianCoefficientNameBounds.subst_unit,pw,subst_ap2,PTm.subst_num,
    one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using raw

/-- The actual growing-weight stage compared with the exact anchor fold
at its own literal cutoff and root sampling clock. -/
theorem cofinal_anchor_against_fold (t q b a : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q (cutoffClock q t)
    let P := entry (block q) b
    let T := valueTable (sndT P) q (fstT P) c
    Γ ⊢[PRAAx] distanceBounded (RawCharacterWeightPrecision.cofinalWeightSample t q b a one zero zero one)
      (RetainedTaylorAnchorFold.fold T (q*dyadic t) q a) (pw (num 3) (num 8)) (unit (t+t)) := by
  let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q (cutoffClock q t)
  let N := q*dyadic t
  let R : PTm n := pw (num 3) (num 8)
  let K := weightClock q t
  have pay : Γ ⊢[PRAAx] le ((N*R)*unit (t+t)) (R*unit K) :=
    le_congr (by dsimp only [N]; ipra_ring) (.eqRefl _) (mul_le_mul_left R (growing_weight_clock_payment q t))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive K) (unit_positive (t+t)) pay
    (raw_against_fold N q b c K (cutoffClock q t) a hq hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterIntegralAnchor
