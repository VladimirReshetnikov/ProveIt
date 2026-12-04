import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorFiniteExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorHornerRefinement
import IPRADerivations.Analysis.Polynomials.Evaluation.Bounds.GaussianEuclideanPolynomialMajorant

/-! # Shared sampling for the original retained Taylor evaluator on the unit disk -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorCommonSampling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GeneratedExponentTables (block count subst_count subst_block)
open NonprincipalExponentCoefficient (valueTable subst_valueTable scheduledExponentCoefficient)
open NonprincipalExponentTaylorTable (scheduledTable scheduled_lookup scheduled_length)
open QuarticTaylorCoefficientProgram (anchor logCost logStage subst_anchor subst_logStage)
open QuarticTaylorBudgets
  (termCountFor termCountFor_positive coefficientPrecisionFor strictBinaryLength
   subst_termCountFor subst_coefficientPrecisionFor)
open NonprincipalTaylorCoefficientProgram (cutoff valuePrecision subst_cutoff subst_valuePrecision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianRationalPowerExpansion (terms terms_lookup terms_length partialSum power_expansion subst_terms)
open GaussianEuclideanPolynomialMajorant (entryBody entry_at horner_sum)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalReciprocal (power bounded_power bound_congr)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open RetainedTaylorFiniteExponential (cell degree_term interchange)
open GaussianRationalFubini (rowSumBody columnSumBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both shared clocks are original observation clocks at the greatest live degree. -/
def rootClock (q J k : PTm n) : PTm n :=
  valuePrecision q J (coefficientPrecisionFor q J k) (pred (termCountFor q J k))

def logClock (q J k : PTm n) : PTm n :=
  logStage (cutoff q J (coefficientPrecisionFor q J k)) (pred (termCountFor q J k))
    (coefficientPrecisionFor q J k)

ipra_subst rootClock [PTm.subst_pred]
ipra_subst logClock [PTm.subst_pred]

private theorem length_mono {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (binaryLength a) (binaryLength b) := by
  refine .orE (lt_or_le (binaryLength b) (binaryLength a)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal a (binaryLength b) Prf.hyp0)
    (le_trans h (binary_length_correct b).andE₁).wk)

private theorem live_clocks (q J k j : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hj : Γ ⊢[PRAAx] lt j (termCountFor q J k)) :
    let s := coefficientPrecisionFor q J k
    let N := cutoff q J s
    Γ ⊢[PRAAx] le (valuePrecision q J s j) (rootClock q J k) ⋏
      le (logStage N j s) (logClock q J k) := by
  let s := coefficientPrecisionFor q J k
  let N := cutoff q J s
  let d := pred (termCountFor q J k)
  have hN := NonprincipalTaylorCoefficientCauchy.cutoff_dyadic_lower q J s zero hq (zero_le s)
  have hp : Γ ⊢[PRAAx] le (pw N j) (pw N d) :=
    pw_le_pw_exp (le_congr (pw_zero two) (.eqRefl _) hN)
      (Common.le_of_lt_succ (lt_congr (.eqRefl _) (Common.pos_of_one_le (termCountFor_positive q J k)) hj))
  have hd : Γ ⊢[PRAAx] le j d :=
    Common.le_of_lt_succ (lt_congr (.eqRefl _) (Common.pos_of_one_le (termCountFor_positive q J k)) hj)
  exact .andI (add_le_add_left (s+two) (length_mono (mul_le_mul_left N hp)))
    (add_le_add_left s (length_mono (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono (mul_le_mul_left N hd) hp)))

/-- The original packet and the two common observation clocks used by the exponential fold. -/
def exponentialData (q b J k z : PTm n) : PTm n :=
  let T := entry (block q) b
  RetainedTaylorFiniteExponential.data (valueTable (sndT T) q (fstT T) (rootClock q J k))
    (logClock q J k) q (anchor J) z

ipra_subst exponentialData [RetainedTaylorFiniteExponential.subst_data,subst_entry,subst_block,subst_valueTable]

private def scheduledTerms (q b J k z : PTm n) : PTm n :=
  let T := entry (block q) b
  terms (scheduledTable (sndT T) q (fstT T) J k) (pred (termCountFor q J k)) z

ipra_subst scheduledTerms [subst_entry,subst_block,PTm.subst_pred,scheduledTable,
  GaussianTaylorRows.subst_table,NonprincipalExponentTaylorTable.subst_pack]

def errorCost : PTm n := two*pw (num 3) (num 8)+productBudget

private theorem common_row_distance (q b J k v z j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor v) (coefficientPrecisionFor q J k))
    (hz : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one) (hi : Γ ⊢[PRAAx] lt j (termCountFor q J k)) :
    let N := cutoff q J (coefficientPrecisionFor q J k)
    Γ ⊢[PRAAx] distanceBounded (inst2 (columnSumBody cell) j (pairT N (exponentialData q b J k z)))
      (inst2 entryBody j (scheduledTerms q b J k z)) (pw (succ (anchor J)) j*errorCost) (unit v) := by
  let s := coefficientPrecisionFor q J k
  let N := cutoff q J s
  let T := entry (block q) b
  let U := scheduledTable (sndT T) q (fstT T) J k
  let M := termCountFor q J k
  let d := pred M
  let j' := monus d j
  let V := valueTable (sndT T) q (fstT T) (rootClock q J k)
  have hm : Γ ⊢[PRAAx] M ≐ succ d := Common.pos_of_one_le (termCountFor_positive q J k)
  have hj : Γ ⊢[PRAAx] le j d := Common.le_of_lt_succ (lt_congr (.eqRefl _) hm hi)
  have hcomp : Γ ⊢[PRAAx] lt j' M :=
    lt_congr (.eqRefl _) hm.eqSymm (Order.lt_succ_of_le (Common.monus_le_self d j))
  have e : Γ ⊢[PRAAx] monus M (succ j') ≐ j :=
    (congrMonus hm (.eqRefl _)).eqTrans
      ((succ_monus_succ d j').eqTrans (GaussianRationalMonicReconstruction.complement d j hj))
  have coeff : Γ ⊢[PRAAx] entry U j' ≐ scheduledExponentCoefficient (sndT T) q (fstT T) J s j :=
    (scheduled_lookup (sndT T) q (fstT T) J k j' hcomp).eqTrans (by
      ipra_congr (scheduledExponentCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,e])
  have obs := (entry_at (Γ := Γ) (scheduledTerms q b J k z) j).eqTrans
    ((terms_lookup U d z j hj).eqTrans (GaussianRationalSyntheticDivision.qmul_congr coeff (.eqRefl _)))
  have clocks := live_clocks q J k j (Common.one_le_of_pos hq) hi
  have dist := RetainedCharacterTablePrecision.scheduled_coefficient_refinement q b J s j
    (rootClock q J k) (logClock q J k) v hq hb hs clocks.andE₁ clocks.andE₂
  have powBound : Γ ⊢[PRAAx] bounded (power z j) (pw (succ (anchor J)) j) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (pw_base_one j) (bounded_power _ _ _ _ (le_refl one) hz)
  have scaled := distance_mul_left_one (unit_positive v) powBound dist
  have f := (degree_term (Γ := Γ) V (logClock q J k) q (anchor J) z j N).eqTrans
    (GaussianRationalPowerAlgebra.qmul_commutative _ _)
  exact distance_congr f.eqSymm (obs.eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _)).eqSymm
    (.eqRefl _) (.eqRefl _) scaled

/-- The original clock reserve pays both the term count and all live
powers of a displacement bounded by the successor of the anchor. -/
theorem scheduled_common_sampling_at_anchor_radius (q b J k v z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) (hz : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one) :
    let s := coefficientPrecisionFor q J k
    let N := cutoff q J s
    let M := termCountFor q J k
    let T := entry (block q) b
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowSumBody cell) N (pairT M (exponentialData q b J k z)))
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) errorCost (unit v) := by
  let s := coefficientPrecisionFor q J k
  let N := cutoff q J s
  let M := termCountFor q J k
  let d := pred M
  let T := entry (block q) b
  let V := valueTable (sndT T) q (fstT T) (rootClock q J k)
  let U := scheduledTable (sndT T) q (fstT T) J k
  let E := scheduledTerms q b J k z
  let x := exponentialData q b J k z
  let R := pw (succ (anchor J)) M
  let w := succ M*R
  let ℓ := strictBinaryLength w
  let u := v+ℓ
  have hm : Γ ⊢[PRAAx] M ≐ succ d := Common.pos_of_one_le (termCountFor_positive q J k)
  have hs : Γ ⊢[PRAAx] le (phasePrecisionFloor u) s :=
    le_congr (by dsimp only [phasePrecisionFloor,u]; ipra_ring) (.eqRefl _)
      (add_le_add_right ℓ (le_trans hk (le_succ_self k)))
  have hrows : Γ ⊢[PRAAx] termsDistance (columnSumBody cell) entryBody M (pairT N x) E (R*errorCost) (unit u) := by
    refine .allI (.impI ?_)
    let sh (v : PTm n) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh M) :: Γ.map Fm.shift
    have qi : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
    have bi : Δ ⊢[PRAAx] lt (sh b) (count (sh q)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using hb.shift.wk
    have si : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh u)) (coefficientPrecisionFor (sh q) (sh J) (sh k)) := by
      simpa only [Δ,sh,s,Fm.shift,Syn.shift,subst_le,subst_phasePrecisionFloor,subst_coefficientPrecisionFor] using hs.shift.wk
    have ii : Δ ⊢[PRAAx] lt i (termCountFor (sh q) (sh J) (sh k)) := by
      simpa only [Δ,sh,M,Syn.shift,subst_termCountFor] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh M))
    have zi : Δ ⊢[PRAAx] bounded (sh z) (succ (anchor (sh J))) one := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,subst_anchor,one,ConciseIPRA.PTm.subst_succ,
        ConciseIPRA.PTm.subst_zero] using hz.shift.wk
    have error := common_row_distance (sh q) (sh b) (sh J) (sh k) (sh u) (sh z) i qi bi si zi ii
    have grow := mul_le_mul_right errorCost
      (pw_le_pw_exp (Common.one_le_succ (anchor (sh J))) (le_of_lt ii))
    have larger := distance_radius_mono_same (unit_positive (sh u)) grow error
    simpa only [sh,i,Δ,Syn.shift,M,N,s,x,E,R,subst_cutoff,subst_coefficientPrecisionFor,subst_pairT,
      subst_exponentialData,subst_scheduledTerms,subst_unit,errorCost,productBudget,pw,subst_ap2,subst_anchor,
      subst_termCountFor,PTm.subst_mul,PTm.subst_add,PTm.subst_num,two,one,ConciseIPRA.PTm.subst_succ,
      ConciseIPRA.PTm.subst_zero] using larger
  have hsum := sum_distance _ _ _ _ _ _ _ (unit_positive u) hrows
  have countEq : Γ ⊢[PRAAx] M ≐ LeanProofs.IPRA.Foundations.SequenceComposition.length E :=
    hm.eqTrans (terms_length U d z).eqSymm
  have eval : Γ ⊢[PRAAx] sum entryBody M E ≐ evaluate U z :=
    (horner_sum E M).eqSymm.eqTrans
      ((congrAp3 GaussianRationalHorner.hornerF countEq (.eqRefl E) (.eqRefl _)).eqTrans
        (power_expansion U d z ((scheduled_length _ _ _ _ _).eqTrans hm)).eqSymm)
  have swap : Γ ⊢[PRAAx] sum (columnSumBody cell) M (pairT N x) ≐ sum (rowSumBody cell) N (pairT M x) :=
    (GaussianRationalFiniteSum.sum_index_congr _ hm (.eqRefl _)).eqTrans
      ((interchange V (logClock q J k) q (anchor J) z N d).eqTrans
        (GaussianRationalFiniteSum.sum_index_congr _ (.eqRefl _) (congrPairT hm.eqSymm (.eqRefl _))))
  have base : Γ ⊢[PRAAx] le (M*R) w := mul_le_mul_right R (le_succ_self M)
  have hbits : Γ ⊢[PRAAx] le w (unit ℓ) :=
    le_trans (le_trans (Common.le_add_monus w one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁
  have budget : Γ ⊢[PRAAx] le ((M*(R*errorCost))*unit v) (errorCost*unit u) :=
    le_congr (by ipra_ring) (congrMul (.eqRefl _) (pw_add two v ℓ).eqSymm)
      (mul_le_mul_left errorCost (mul_le_mul_left (unit v) (le_trans base hbits)))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive u) (unit_positive v) budget
    (distance_congr swap eval (.eqRefl _) (.eqRefl _) hsum)

/-- Shared-clock sampling on the unit disk. -/
theorem scheduled_common_sampling (q b J k v z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) (hz : Γ ⊢[PRAAx] bounded z one one) :
    let s := coefficientPrecisionFor q J k
    let N := cutoff q J s
    let M := termCountFor q J k
    let T := entry (block q) b
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowSumBody cell) N (pairT M (exponentialData q b J k z)))
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) errorCost (unit v) :=
  scheduled_common_sampling_at_anchor_radius q b J k v z hq hb hk
    (GaussianCoefficientNameBounds.bounded_radius_mono_one (Common.one_le_succ (anchor J)) hz)

/-- A live row of the shared-clock fold uses the retained original
character, exact anchor denominator, and common harmonic exponential. -/
theorem shared_dirichlet_term (q b J k z i : PTm n) :
    let M := termCountFor q J k
    let T := entry (block q) b
    let V := valueTable (sndT T) q (fstT T) (rootClock q J k)
    Γ ⊢[PRAAx] inst2 (rowSumBody cell) i (pairT M (exponentialData q b J k z)) ≐
      qmul (RetainedTaylorAnchorFold.summand V q (anchor J) (succ i))
        (GaussianRationalPolynomialExponential.scalarSum
          (qmul (QuarticTaylorCoefficientProgram.negativeLog (logClock q J k) (succ i)) z) (pred M)) := by
  let M := termCountFor q J k
  let T := entry (block q) b
  let V := valueTable (sndT T) q (fstT T) (rootClock q J k)
  have e : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le (termCountFor_positive q J k)
  exact (congrInst2 (rowSumBody cell) (.eqRefl i) (congrPairT e (.eqRefl _))).eqTrans
    (RetainedTaylorFiniteExponential.dirichlet_term V (logClock q J k) q (anchor J) z i (pred M))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorCommonSampling
