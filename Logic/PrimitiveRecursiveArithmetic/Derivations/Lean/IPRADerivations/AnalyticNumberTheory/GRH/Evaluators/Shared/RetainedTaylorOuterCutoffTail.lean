import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorOuterSuffix
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorWideWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorCommonSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSharedCutoffTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorDegreeBudget

/-!
# Short-prefix sampling at the original report outer radius

The literal coefficient suffix is controlled at the full outer scale.
Contract that scale to the actual displacement and sum the original
finite degrees. The common Taylor clocks remain unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorOuterCutoffTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalFubini (columnSumBody rowSumBody)
open GaussianRationalHorner (canonical subst_canonical evaluate)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (valueTable)
open NonprincipalExponentTaylorTable (scheduledTable)
open NonprincipalTaylorCoefficientProgram (coefficient cutoff)
open NonprincipalTaylorWideWeight (radiusNumerator contract_scaled_distance)
open QuarticTaylorBudgets (anchor_positive coefficientPrecisionFor termCountFor termCountFor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedCharacterDyadicCycle (cyclePrecision)
open RetainedTaylorCommonSampling (exponentialData rootClock logClock errorCost scheduled_common_sampling_at_anchor_radius)
open RetainedTaylorDegreeBudget (outerNumerator subst_outerNumerator radius_numerators)
open RetainedTaylorFiniteExponential (cell degree_term interchange)
open RetainedTaylorOuterSuffix (suffixCost retained_scaled_suffix_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem outer_numerator_exact (J : PTm n) :
    Γ ⊢[PRAAx] outerNumerator J ≐ radiusNumerator (pred (anchor J)) := by
  have a := Common.pos_of_one_le (anchor_positive (Γ := Γ) J)
  have b : Γ ⊢[PRAAx] RetainedTaylorDegreeBudget.blockSize J ≐ succ (radiusNumerator (pred (anchor J))) :=
    (congrMul (.eqRefl (unit (num 7))) a).eqTrans
      ((congrMul (pw_numeral 2 7) (.eqRefl _)).eqTrans (by unfold radiusNumerator; ipra_ring))
  exact succ_inj ((radius_numerators J).andE₂.andE₂.eqSymm.eqTrans b)

theorem outer_inside_anchor_radius (J z : PTm n)
    (hz : Γ ⊢[PRAAx] bounded z (outerNumerator J) (num 128)) :
    Γ ⊢[PRAAx] bounded z (succ (anchor J)) one := by
  have hx := (radius_numerators (Γ := Γ) J).andE₂.andE₁
  have b : Γ ⊢[PRAAx] RetainedTaylorDegreeBudget.blockSize J ≐ num 128*anchor J :=
    congrMul (pw_numeral 2 7) (.eqRefl _)
  have hi := mul_le_mul_left (num 128) (le_succ_self (Γ := Γ) (anchor J))
  have pay : Γ ⊢[PRAAx] le (outerNumerator J*one) (succ (anchor J)*num 128) :=
    le_congr (Common.mul_one_right _).eqSymm (mul_comm _ _)
      (le_trans (le_congr (.eqRefl _) b hx) hi)
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    (Common.one_le_succ (num 127)) (le_refl one) pay hz

private theorem degree_window (q b J c p z H L j s v : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (outerNumerator J) (num 128))
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) (succ H))
    (hClock : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q v)) c)
    (hPay : Γ ⊢[PRAAx] le (((H+q*L)+H)*unit s) (unit v)) :
    Γ ⊢[PRAAx] distanceBounded
      (inst2 (columnSumBody cell) j (pairT (H+q*L) (RetainedTaylorSharedCutoffTail.data q b J c p z)))
      (inst2 (columnSumBody cell) j (pairT H (RetainedTaylorSharedCutoffTail.data q b J c p z)))
      (suffixCost q J) (unit s) := by
  let T := entry (block q) b
  let V := valueTable (sndT T) q (fstT T) c
  let a := pred (anchor J)
  have r := GaussianRationalReciprocal.bound_congr (.eqRefl _) (outer_numerator_exact J) (.eqRefl _) hz
  have suffix := retained_scaled_suffix_distance q b H L c p J j s v hq hb hH hClock hPay
  have dist := contract_scaled_distance a j z (coefficient V (H+q*L) p q (anchor J) j)
    (coefficient V H p q (anchor J) j) (suffixCost q J) (unit s) hc r (unit_positive s) suffix
  have read (N : PTm n) := (degree_term (Γ := Γ) V p q (anchor J) z j N).eqTrans (qmul_commutative _ _)
  exact distance_congr (read _).eqSymm (read _).eqSymm (.eqRefl _) (.eqRefl _) dist

/-- Shorten a whole-period suffix of the original shared-clock Taylor fold
at the full outer radius. -/
theorem shared_cutoff_distance (q b J c p z H L d s v : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (outerNumerator J) (num 128))
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) (succ H))
    (hClock : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q v)) c)
    (hPay : Γ ⊢[PRAAx] le (((H+q*L)+H)*unit s) (unit v)) :
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowSumBody cell) (H+q*L) (pairT (succ d) (RetainedTaylorSharedCutoffTail.data q b J c p z)))
      (sum (rowSumBody cell) H (pairT (succ d) (RetainedTaylorSharedCutoffTail.data q b J c p z)))
      (succ d*suffixCost q J) (unit s) := by
  let x := RetainedTaylorSharedCutoffTail.data q b J c p z
  let f := columnSumBody cell
  have comparisons : Γ ⊢[PRAAx] termsDistance f f (succ d) (pairT (H+q*L) x) (pairT H x)
      (suffixCost q J) (unit s) := by
    refine .allI (.impI ?_)
    let sh (a : PTm n) := Syn.shift a
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh (succ d)) :: Γ.map Fm.shift
    have qs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
    have bs : Δ ⊢[PRAAx] lt (sh b) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,GeneratedExponentTables.subst_count] using hb.shift.wk
    have cs : Δ ⊢[PRAAx] canonical (sh z) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_canonical] using hc.shift.wk
    have zs : Δ ⊢[PRAAx] bounded (sh z) (outerNumerator (sh J)) (num 128) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,subst_outerNumerator,PTm.subst_num] using hz.shift.wk
    have hs : Δ ⊢[PRAAx] le (unit (num 257*sh s)) (succ (sh H)) := by
      simpa [Δ,sh,Fm.shift,Syn.shift,GaussianCoefficientNameBounds.subst_unit] using hH.shift.wk
    have fs : Δ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision (sh q) (sh v))) (sh c) := by
      simpa [Δ,sh,Fm.shift,Syn.shift,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,
        RetainedCharacterDyadicCycle.subst_cyclePrecision] using hClock.shift.wk
    have ps : Δ ⊢[PRAAx] le (((sh H+sh q*sh L)+sh H)*unit (sh s)) (unit (sh v)) := by
      simpa [Δ,sh,Fm.shift,Syn.shift,GaussianCoefficientNameBounds.subst_unit] using hPay.shift.wk
    simpa only [Δ,sh,i,x,f,Syn.shift,subst_pairT,RetainedTaylorSharedCutoffTail.subst_data,PTm.subst_add,
      PTm.subst_mul,PTm.subst_num,subst_ap2,pw,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero,GaussianCoefficientNameBounds.subst_unit,suffixCost,QuarticTaylorCoefficientProgram.subst_anchor] using
      degree_window (sh q) (sh b) (sh J) (sh c) (sh p) (sh z) (sh H) (sh L) i (sh s) (sh v) qs bs cs zs hs fs ps
  let T := entry (block q) b
  let V := valueTable (sndT T) q (fstT T) c
  exact distance_congr (interchange V p q (anchor J) z (H+q*L) d) (interchange V p q (anchor J) z H d)
    (.eqRefl _) (.eqRefl _) (sum_distance f f _ _ _ _ _ (unit_positive s) comparisons)

/-- The widest short prefix of the original scheduled Taylor sample.
The caller pays the outer residual and the literal mean correction. -/
theorem scheduled_short_cutoff_sampling (q b J k v z h s u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k)
    (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z (outerNumerator J) (num 128))
    (hHN : Γ ⊢[PRAAx] le (q*h) (cutoff q J (coefficientPrecisionFor q J k)))
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) (succ (q*h)))
    (hClock : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q u)) (rootClock q J k))
    (hMeanPay : Γ ⊢[PRAAx] le ((cutoff q J (coefficientPrecisionFor q J k)+q*h)*unit s) (unit u))
    (hTermPay : Γ ⊢[PRAAx] le (termCountFor q J k*unit v) (unit s)) :
    let M := termCountFor q J k
    let T := entry (block q) b
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowSumBody cell) (q*h) (pairT M (exponentialData q b J k z)))
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) (suffixCost q J+errorCost) (unit v) := by
  let S := coefficientPrecisionFor q J k
  let E := (anchor J+one)*unit (succ S)
  let N := cutoff q J S
  let H := q*h
  let M := termCountFor q J k
  let L := monus E h
  let x := exponentialData q b J k z
  let R := suffixCost q J
  let f := rowSumBody cell
  have sub : Γ ⊢[PRAAx] le h E := Common.mul_cancel_le (Common.one_le_of_pos hq) hHN
  have e : Γ ⊢[PRAAx] N ≐ H+q*L :=
    (congrMul (.eqRefl q) (eq_add_of_le sub)).eqTrans (by dsimp only [H]; ipra_ring)
  have mean := le_congr (congrMul (congrAdd e (.eqRefl H)) (.eqRefl _)) (.eqRefl _) hMeanPay
  have hm : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le (termCountFor_positive q J k)
  have left : Γ ⊢[PRAAx] sum f (H+q*L) (pairT (succ (pred M)) x) ≐ sum f N (pairT M x) :=
    sum_index_congr f e.eqSymm (congrPairT hm.eqSymm (.eqRefl _))
  have right : Γ ⊢[PRAAx] sum f H (pairT (succ (pred M)) x) ≐ sum f H (pairT M x) :=
    sum_index_congr f (.eqRefl H) (congrPairT hm.eqSymm (.eqRefl _))
  have err := distance_congr left right (congrMul hm.eqSymm (.eqRefl R)) (.eqRefl _)
    (shared_cutoff_distance q b J (rootClock q J k) (logClock q J k) z H L (pred M) s u hq hb hc hz hH hClock mean)
  have budget : Γ ⊢[PRAAx] le ((M*R)*unit v) (R*unit s) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left R hTermPay)
  have d := unit_positive (Γ := Γ) v
  exact distance_triangle_same _ _ _ _ _ _ d
    (distance_symmetric _ _ _ _ d (distance_radius_mono _ _ _ _ _ _ (unit_positive s) d budget err))
    (scheduled_common_sampling_at_anchor_radius q b J k v z hq hb hk (outer_inside_anchor_radius J z hz))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorOuterCutoffTail
