import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterCorrectedFold
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorScheduledDegreeRefinement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorOuterBudget

/-! # Bounds for the original report Taylor coefficients at their outer radius -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorOuterBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GeneratedExponentTables (block count)
open QuarticTaylorCoefficientProgram (anchor logStage)
open QuarticTaylorBudgets (termCountFor termCountFor_positive subst_termCountFor anchor_positive)
open RetainedTaylorDegreeBudget (outerNumerator magnitude radius_numerators subst_outerNumerator subst_magnitude)
open RetainedTaylorHornerRefinement (tableAt subst_tableAt)
open RetainedTaylorScheduledDegreeRefinement (outerBound commonClock)
open RetainedCharacterDyadicCycle (cyclePrecision scheduled_cycle_dyadic_of_input_precision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedCharacterCycle (cycleSum)
open NonprincipalOuterMeanCorrection (scale scheduled_scaled_correction)
open NonprincipalOuterCorrectedFold (corrected_scaled_bound)
open NonprincipalOuterExponentialStep (outerScale)
open NonprincipalTaylorCoefficientProgram (cutoff valuePrecision)
open NonprincipalExponentCoefficient (scheduledExponentCoefficient)
open NonprincipalExponentTaylorTable (packed_at_pack)
open GaussianDominantPairAlgebra (radiusPoint radius_represents radius_congr)
open GaussianRationalHorner (qmul canonical_unique ofGaussian_canonical)
open GaussianRationalReciprocal (power bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPolynomialDilation (dilated subst_dilated dilated_lookup dilated_length)
open GaussianRationalTravelScaling (radius subst_radius)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianRationalMetric (bounded)
open GaussianRationalDistanceOrder (distance_symmetric norm_from_distance_same)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem radius_eq_scale (J : PTm n) :
    Γ ⊢[PRAAx] radius (outerNumerator J) (num 128) ≐ outerScale (pred (anchor J)) := by
  let A := anchor J
  let B := outerNumerator J
  let P := num 128*pred A+num 127
  let D : PTm n := num 128
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ (num 127)
  have hA := Common.pos_of_one_le (anchor_positive (Γ := Γ) J)
  have he : Γ ⊢[PRAAx] succ P ≐ succ B := by
    have e₁ : Γ ⊢[PRAAx] succ P ≐ num 128*succ (pred A) := by
      dsimp only [P]
      ipra_ring
    have e₂ : Γ ⊢[PRAAx] num 128*A ≐ RetainedTaylorDegreeBudget.blockSize J :=
      congrMul (pw_numeral 2 7).eqSymm (.eqRefl A)
    exact e₁.eqTrans ((congrMul (.eqRefl _) hA.eqSymm).eqTrans (e₂.eqTrans (radius_numerators J).andE₂.andE₂))
  let f := RationalCubeMidpoint.fraction P D
  have e : Γ ⊢[PRAAx] radiusPoint P D ≐ RationalGaussianEmbedding.embed f :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hD) (RationalGaussianEmbedding.embed_canonical _) hD
      (radius_represents P D hD)
      (RationalGaussianEmbedding.embed_from_representation _ _ _ (RationalCubeMidpoint.fraction_represents P D hD))
  exact (radius_congr (succ_inj he).eqSymm (.eqRefl D)).eqTrans e

/-- The one-unit mean-correction error fits the same explicit cap at the
original root, weight and cutoff clocks. -/
theorem original_coefficient_bound (q b J s j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero)) s) :
    let T := entry (block q) b
    Γ ⊢[PRAAx] bounded
      (qmul (scale J j) (scheduledExponentCoefficient (sndT T) q (fstT T) J s j))
      ((two*(q*(pw (num 3) (num 8)+one)))*(num 514*anchor J)+one) one := by
  let T := entry (block q) b
  let t := valuePrecision q J s j
  let L := (anchor J+one)*pw two (succ s)
  let N := cutoff q J s
  let p := logStage N j s
  let R : PTm n := pw (num 3) (num 8)
  let B := (two*(q*(R+one)))*(num 514*anchor J)
  have h₁ : Γ ⊢[PRAAx] le one q := Common.one_le_of_pos hq
  have hx := scheduled_cycle_dyadic_of_input_precision q b J s j zero hq hb hs
  have hc : Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) t) (q*one) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (pw_zero two)
      (GaussianCoefficientNameBounds.bounded_radius_mono_same (GaussianCoefficientNameBounds.unit_positive zero)
        (le_congr (.eqRefl _) (Common.mul_one_right q).eqSymm h₁) hx)
  have bound := corrected_scaled_bound (sndT T) q (fstT T) t p J j L R one one h₁
    (le_refl one) (le_refl one) (CorrectedCharacterAbel.retained_original_radius q b t h₁ hb) hc
  have e := scheduled_scaled_correction q b J s j hq hb hs
  exact bound_congr (.eqRefl _) (add_comm one B) (.eqRefl _)
    (norm_from_distance_same (le_refl one) (distance_symmetric _ _ _ _ (le_refl one) e) bound)

private theorem dilated_table_row (q b J k s i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (termCountFor q J k)) :
    let T := entry (block q) b
    let N := termCountFor q J k
    let j := monus (pred N) i
    Γ ⊢[PRAAx] entry (dilated (tableAt q b J k s) (pred N) (radius (outerNumerator J) (num 128))) i ≐
      qmul (scale J j) (scheduledExponentCoefficient (sndT T) q (fstT T) J s j) := by
  let T := entry (block q) b
  let N := termCountFor q J k
  let j := monus (pred N) i
  let z := radius (outerNumerator J) (num 128)
  let C := tableAt q b J k s
  have hN := Common.pos_of_one_le (termCountFor_positive (Γ := Γ) q J k)
  have ii : Γ ⊢[PRAAx] le i (pred N) := Common.le_of_lt_succ (lt_congr (.eqRefl _) hN hi)
  have ej : Γ ⊢[PRAAx] monus N (succ i) ≐ j :=
    (congrMonus hN (.eqRefl _)).eqTrans (succ_monus_succ _ _)
  have original : Γ ⊢[PRAAx] entry C i ≐ scheduledExponentCoefficient (sndT T) q (fstT T) J s j :=
    (GaussianTaylorRows.lookup _ _ _ _ _ _ hi).eqTrans
      ((packed_at_pack (sndT T) q (fstT T) J s (monus N (succ i))).eqTrans (by
        ipra_congr (scheduledExponentCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
          with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,ej]))
  have pp : Γ ⊢[PRAAx] power z j ≐ scale J j := by
    unfold scale
    ipra_congr (power (var 0) (var 1) : PTm 2) with [radius_eq_scale J,.eqRefl j]
  exact (dilated_lookup C (pred N) z i ii).eqTrans
    ((qmul_congr original pp).eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _))

/-- All live storage rows in the actual dilated coefficient table obey
the same cap, after the uniform sampling and numerical inequalities. -/
theorem bounded_table (q b J k s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q zero)) s)
    (hn : Γ ⊢[PRAAx] le ((two*(q*(pw (num 3) (num 8)+one)))*(num 514*anchor J)+one) (magnitude q J)) :
    Γ ⊢[PRAAx] coefficientBounds
      (dilated (tableAt q b J k s) (pred (termCountFor q J k)) (radius (outerNumerator J) (num 128)))
      (magnitude q J) := by
  let z := radius (outerNumerator J) (num 128)
  let N := termCountFor q J k
  let C := tableAt q b J k s
  let E := dilated C (pred N) z
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (sh E)) :: Γ.map Fm.shift
  let Ns := termCountFor (sh q) (sh J) (sh k)
  let Ds := dilated (tableAt (sh q) (sh b) (sh J) (sh k) (sh s)) (pred Ns)
      (radius (outerNumerator (sh J)) (num 128))
  have se : sh E = Ds := by
    simp only [sh,E,Syn.shift,Ds,C,z,N,Ns,subst_dilated,subst_tableAt,PTm.subst_pred,
      subst_termCountFor,subst_radius,subst_outerNumerator,PTm.subst_num]
  have len : Δ ⊢[PRAAx] length (sh E) ≐ Ns := by
    rw [se]
    exact (dilated_length _ _ _).eqTrans
      (Common.pos_of_one_le (termCountFor_positive (sh q) (sh J) (sh k))).eqSymm
  have hi : Δ ⊢[PRAAx] lt i Ns := lt_congr (.eqRefl _) len Prf.hyp0
  have qs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
  have bs : Δ ⊢[PRAAx] lt (sh b) (count (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,GeneratedExponentTables.subst_count] using hb.shift.wk
  have ss : Δ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision (sh q) zero)) (sh s) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,RetainedCharacterDyadicCycle.subst_cyclePrecision,
      CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,ConciseIPRA.PTm.subst_zero] using hs.shift.wk
  have nn : Δ ⊢[PRAAx] le ((two*(sh q*(pw (num 3) (num 8)+one)))*(num 514*anchor (sh J))+one)
      (magnitude (sh q) (sh J)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_mul,PTm.subst_add,subst_ap2,
      two,one,pw,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
      QuarticTaylorCoefficientProgram.subst_anchor,subst_magnitude] using hn.shift.wk
  have h := original_coefficient_bound (sh q) (sh b) (sh J) (sh s) (monus (pred Ns) i) qs bs ss
  have rr : Δ ⊢[PRAAx] bounded (entry Ds i) (magnitude (sh q) (sh J)) one :=
    bound_congr (dilated_table_row (sh q) (sh b) (sh J) (sh k) (sh s) i hi).eqSymm
      (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one nn h)
  rw [← se] at rr
  simpa only [Δ,i,sh,E,C,N,z,Syn.shift,subst_magnitude] using rr

open RetainedTaylorOuterBudget (cycle_floor_le_common_precision corrected_outer_cap_le_magnitude)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedTaylorScheduledDegreeRefinement (comparisonBudget)
open NonprincipalExponentTaylorTable (scheduledTable)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT)
open QuadraticRightBoxGrid (centeredVertex)

/-- The original scheduled coefficient table satisfies the entire outer bound
in the object theory for every live retained packet. -/
theorem outer_bound (q b J k l : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q)) :
    Γ ⊢[PRAAx] outerBound q b J k l :=
  bounded_table q b J l (commonClock q J k l) hq hb
    (cycle_floor_le_common_precision q J k l) (corrected_outer_cap_le_magnitude q J)

/-- The original varying-degree evaluations at both scheduled coefficient
clocks agree to the report's dyadic allowance inside its inner disk. -/
theorem scheduled_degree_refinement (q b J k l v z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) (hkl : Γ ⊢[PRAAx] le k l)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128)) :
    let T := entry (block q) b
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (scheduledTable (sndT T) q (fstT T) J l) z)
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) comparisonBudget (unit v) :=
  RetainedTaylorScheduledDegreeRefinement.scheduled_degree_refinement q b J k l v z
    hq hb hk hkl hc hz (outer_bound q b J k l hq hb)

/-- In particular the comparison at every active report mesh vertex has
only the original packet, mesh and precision guards. -/
theorem report_vertex_degree_refinement (q b x y D k l v i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) (hkl : Γ ⊢[PRAAx] le k l)
    (hS : Γ ⊢[PRAAx] le one (denominatorT q (reportLT x) (reportHT y) D))
    (hl : Γ ⊢[PRAAx] le (firstT q (reportLT x) (reportHT y) D) i)
    (hi : Γ ⊢[PRAAx] le i (num 4*denominatorT q (reportLT x) (reportHT y) D))
    (hj : Γ ⊢[PRAAx] le j (two*(reportHT y*denominatorT q (reportLT x) (reportHT y) D))) :
    let T := entry (block q) b
    let J := reportJT q y
    let S := denominatorT q (reportLT x) (reportHT y) D
    let z := centeredVertex J S (reportHT y) i j
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (scheduledTable (sndT T) q (fstT T) J l) z)
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) comparisonBudget (unit v) :=
  RetainedTaylorScheduledDegreeRefinement.report_vertex_degree_refinement q b x y D k l v i j
    hq hb hk hkl hS hl hi hj (outer_bound q b (reportJT q y) k l hq hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorOuterBound
