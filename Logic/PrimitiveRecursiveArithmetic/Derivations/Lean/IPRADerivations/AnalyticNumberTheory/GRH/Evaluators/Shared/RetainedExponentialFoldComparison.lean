import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPrunedSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorPrunedSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorEvaluationName
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterHarmonicExponentialReading

/-!
# Lift weighted exponential row comparisons to the original retained folds

Both finite sums use the same sampled root table and positive Dirichlet
indices. A bound for the scalar weight and phase therefore pays the full
comparison with the existing retained character radius.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExponentialFoldComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open GeneratedExponentTables (block count subst_block subst_count)
open NonprincipalExponentCoefficient (valueTable subst_valueTable)
open GaussianPeriodicSums (row_radius_at)
open CharacterMeanZeroTable (rowBody row_body_at)
open CorrectedCharacterAbel (retained_original_radius)
open CorrectedCharacterScheduledTail (tableData subst_tableData)
open ComplexQuarticVariation (weightedPhase subst_weightedPhase)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalFubini (rowSumBody)
open RetainedTaylorFiniteExponential (cell dirichlet_term)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianReciprocalHorner (qmul_associative)
open QuarticTaylorCoefficientProgram (negativeLog subst_negativeLog)
open RetainedTaylorAnchorFold (reciprocal subst_reciprocal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The scalar factor of the finite Dirichlet row at a fixed harmonic
mesh and inclusive Taylor degree. -/
def finiteWeight (A j d z N : PTm n) : PTm n :=
  qmul (reciprocal A N) (scalarSum (qmul (negativeLog j N) z) d)

ipra_subst finiteWeight [GaussianRationalPolynomialExponential.scalarSum]

/-- Only the original scalar weights are compared here. The retained
root table is shared by the two folds. -/
def weightRows (H K p a b tpos tneg den A j d z E D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift H) ⟶
    distanceBounded
      (weightedPhase (Syn.shift K) (Syn.shift p) (Syn.shift a) (Syn.shift b)
        (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den) (succ (var 0)))
      (finiteWeight (Syn.shift A) (Syn.shift j) (Syn.shift d) (Syn.shift z) (succ (var 0)))
      (Syn.shift E) (Syn.shift D))

ipra_subst weightRows [Syn.subst_shift,Syn.shift_subst]

theorem weight_row_at (H K p a b tpos tneg den A j d z E D i : PTm n)
    (h : Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den A j d z E D)
    (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den (succ i))
      (finiteWeight A j d z (succ i)) E D := by
  have e := h.allE i
  simp only [Fm.subst_imp,subst_lt,GaussianRationalMetric.subst_distanceBounded,
    subst_weightedPhase,subst_finiteWeight,ConciseIPRA.PTm.subst_succ,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at e
  exact .impE e hi

private theorem character_row_radius (q ordinal c i : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt ordinal (count q)) :
    let T := entry (block q) ordinal
    let V := valueTable (sndT T) q (fstT T) c
    Γ ⊢[PRAAx] bounded (entry V (rem (succ i) q)) (pw (num 3) (num 8)) one := by
  let T := entry (block q) ordinal
  let V := valueTable (sndT T) q (fstT T) c
  have cap := retained_original_radius q ordinal c (Common.one_le_of_pos hq) hb
  simpa only [row_body_at] using
    row_radius_at rowBody q V (pw (num 3) (num 8)) one (rem (succ i) q) cap (rem_lt' hq (succ i))

private theorem exponential_row_at (V q A j d z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowSumBody cell) i
      (pairT (succ d) (RetainedTaylorFiniteExponential.data V j q A z)) ≐
      qmul (entry V (rem (succ i) q)) (finiteWeight A j d z (succ i)) := by
  let N := succ i
  let C := entry V (rem N q)
  let W := reciprocal A N
  let X := scalarSum (qmul (negativeLog j N) z) d
  exact (dirichlet_term V j q A z i d).eqTrans (qmul_associative C W X)

/-- A uniform scalar row comparison gives a finite raw-to-Taylor
comparison at the same cutoff in the object theory. -/
theorem raw_prefix_against_taylor_fold (H q ordinal c K p a b tpos tneg den A j d z E D : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt ordinal (count q))
    (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den A j d z E D) :
    let T := entry (block q) ordinal
    let V := valueTable (sndT T) q (fstT T) c
    Γ ⊢[PRAAx] distanceBounded
      (RawCharacterPrunedSampling.shortPrefix H q ordinal c K p a b tpos tneg den)
      (sum (rowSumBody cell) H (pairT (succ d) (RetainedTaylorFiniteExponential.data V j q A z)))
      (H*(pw (num 3) (num 8)*E)) D := by
  let T := entry (block q) ordinal
  let V := valueTable (sndT T) q (fstT T) c
  let x := tableData V q K p a b tpos tneg den
  let y := pairT (succ d) (RetainedTaylorFiniteExponential.data V j q A z)
  exact sum_distance CorrectedCharacterWeightedTail.body (rowSumBody cell) H x y _ _ hD
    (.allI (.impI (by
      let sh (t : PTm n) := Syn.shift t
      let i : PTm (n+1) := var 0
      let Δ := lt i (sh H) :: Γ.map Fm.shift
      let U := entry (block (sh q)) (sh ordinal)
      let W := valueTable (sndT U) (sh q) (fstT U) (sh c)
      have qs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
        simpa only [Δ,sh,Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hq.shift.wk
      have bs : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
        simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using hb.shift.wk
      have rh : Δ ⊢[PRAAx] weightRows (sh H) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg)
          (sh den) (sh A) (sh j) (sh d) (sh z) (sh E) (sh D) := by
        simpa only [Δ,sh,Fm.shift,Syn.shift,subst_weightRows] using h.shift.wk
      have row := weight_row_at (sh H) (sh K) (sh p) (sh a) (sh b) (sh tpos) (sh tneg)
        (sh den) (sh A) (sh j) (sh d) (sh z) (sh E) (sh D) i rh (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh H))
      have radius := character_row_radius (sh q) (sh ordinal) (sh c) i qs bs
      have error := distance_mul_left_one (Order.shift_one_le hD).wk radius row
      have lhs := CorrectedCharacterScheduledTail.body_at (Γ := Δ) W (sh q) (sh K) (sh p) (sh a) (sh b)
        (sh tpos) (sh tneg) (sh den) i
      have rhs := exponential_row_at (Γ := Δ) W (sh q) (sh A) (sh j) (sh d) (sh z) i
      simpa only [Δ,sh,i,W,U,x,y,V,T,Syn.shift,subst_tableData,subst_valueTable,subst_block,subst_entry,
        subst_fstT,subst_sndT,subst_pairT,RetainedTaylorFiniteExponential.subst_data,PTm.subst_mul,pw,subst_ap2,
        PTm.subst_num,ConciseIPRA.PTm.subst_succ] using
        distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _) error)))

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalDistanceOrder
  (distance_radius_mono distance_triangle_same distance_symmetric)
open RetainedTaylorCommonSampling (rootClock logClock errorCost exponentialData)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor termCountFor_positive)

def prefixComparisonCost (R E T : PTm n) : PTm n :=
  R+pw (num 3) (num 8)*E+(T+errorCost+one)

def comparisonCostWithTail (q R E T : PTm n) : PTm n :=
  prefixComparisonCost (RawCharacterPrunedSampling.comparisonCost q R) E T

def comparisonCost (q R E : PTm n) : PTm n :=
  comparisonCostWithTail q R E (pw (num 3) (num 8))

/-- The Taylor-side estimate used in the fold comparison, at the
original scheduled table and the literal common prefix. -/
def taylorPrefixDistance (q ordinal J s k H z : PTm n)
    (Tcost : PTm n := pw (num 3) (num 8)) : Fm PTm n :=
  let T := entry (block q) ordinal
  let M := termCountFor q J k
  distanceBounded
    (sum (rowSumBody cell) H (pairT M (exponentialData q ordinal J k z)))
    (evaluate (NonprincipalExponentTaylorTable.scheduledTable (sndT T) q (fstT T) J k) z)
    (Tcost+errorCost) (unit s)

/-- Compare a raw observation to the actual Taylor name using the two
estimates at a fixed common prefix. Each name keeps its own sampling clock. -/
theorem observation_against_taylor_of_prefix
    (q ordinal J s k H z K p a b tpos tneg den rawSample Rcost E Tcost : PTm n)
    (hTaylor : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J z)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hRawPrefix : Γ ⊢[PRAAx] distanceBounded rawSample
      (RawCharacterPrunedSampling.shortPrefix H q ordinal (rootClock q J k) K p a b tpos tneg den)
      Rcost (unit s))
    (hTaylorFold : Γ ⊢[PRAAx] taylorPrefixDistance q ordinal J s k H z Tcost)
    (hRows : Γ ⊢[PRAAx] weightRows H K p a b tpos tneg den
      (anchor J) (logClock q J k) (pred (termCountFor q J k)) z E
      (unit (RawCharacterPrunedSampling.inputPrecision s H))) :
    Γ ⊢[PRAAx] distanceBounded rawSample
      (ap2 RetainedTaylorEvaluationName.nameF s (RetainedTaylorEvaluationName.data q ordinal J z))
      (prefixComparisonCost Rcost E Tcost) (unit s) := by
  let P := RawCharacterPrunedSampling.inputPrecision s H
  let M := termCountFor q J k
  let R₀ : PTm n := pw (num 3) (num 8)
  let T := entry (block q) ordinal
  let x := exponentialData q ordinal J k z
  let f := rowSumBody cell
  let c := rootClock q J k
  have hq : Γ ⊢[PRAAx] q ≐ succ (pred q) := hTaylor.andE₁
  have hb : Γ ⊢[PRAAx] lt ordinal (count q) := hTaylor.andE₂.andE₁
  have cmp := raw_prefix_against_taylor_fold H q ordinal c K p a b tpos tneg den
    (anchor J) (logClock q J k) (pred M) z E (unit P) hq hb (unit_positive P) hRows
  have countEq : Γ ⊢[PRAAx] M ≐ succ (pred M) := Common.pos_of_one_le (termCountFor_positive q J k)
  have xFold : Γ ⊢[PRAAx] sum f H (pairT (succ (pred M)) x) ≐ sum f H (pairT M x) :=
    GaussianRationalFiniteSum.sum_index_congr f (.eqRefl H) (congrPairT countEq.eqSymm (.eqRefl x))
  have hPow : Γ ⊢[PRAAx] unit P ≐ unit s*unit (binaryLength H) :=
    pw_add two s (binaryLength H)
  have pay : Γ ⊢[PRAAx] le ((H*(R₀*E))*unit s) ((R₀*E)*unit P) :=
    le_congr (by ipra_ring) (congrMul (.eqRefl _) hPow.eqSymm)
      (mul_le_mul_left (R₀*E) (mul_le_mul_left (unit s) (binary_length_correct (Γ := Γ) H).andE₁))
  have fold := distance_radius_mono _ _ _ _ _ _ (unit_positive P) (unit_positive s) pay
    (distance_congr (.eqRefl _) xFold (.eqRefl _) (.eqRefl _) cmp)
  have e := RetainedTaylorEvaluationName.scheduled_at (Γ := Γ) q ordinal J k z
  have later := RetainedTaylorEvaluationName.later_observation s k q ordinal J z hTaylor hk
  have tail : Γ ⊢[PRAAx] distanceBounded
      (evaluate (NonprincipalExponentTaylorTable.scheduledTable (sndT T) q (fstT T) J k) z)
      (ap2 RetainedTaylorEvaluationName.nameF s (RetainedTaylorEvaluationName.data q ordinal J z)) one (unit s) :=
    distance_congr e (RetainedTaylorEvaluationName.sample_at s q ordinal J z).eqSymm (.eqRefl _) (.eqRefl _) later
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive s)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) hRawPrefix fold)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) hTaylorFold tail)

/-- Combine the original raw prefix estimate, common row bounds and
a Taylor prefix estimate at the same cutoff. -/
theorem names_against_common_rows_with_tail (q ordinal J s k t z K p a b tpos tneg den R E Tcost : PTm n)
    (hRaw : Γ ⊢[PRAAx] RawCharacterCauchyName.source q ordinal a b tpos tneg den R)
    (hTaylor : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J z)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hst : Γ ⊢[PRAAx] le s t)
    (hStart : Γ ⊢[PRAAx] le R (RawCharacterPrunedSampling.shortCutoff q t))
    (hTaylorFold : Γ ⊢[PRAAx] taylorPrefixDistance q ordinal J s k (RawCharacterPrunedSampling.shortCutoff q t) z Tcost)
    (hRoot : Γ ⊢[PRAAx] le
      (CharacterRootPhaseCutoffs.phasePrecisionFloor
        (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)))
      (rootClock q J k))
    (hK : Γ ⊢[PRAAx] le (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)) K)
    (hp : Γ ⊢[PRAAx] le (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)) p)
    (hRows : Γ ⊢[PRAAx] weightRows (RawCharacterPrunedSampling.shortCutoff q t) K p a b tpos tneg den
      (anchor J) (logClock q J k) (pred (termCountFor q J k)) z E
      (unit (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)))) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterGrowingWeightName.nameF s (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R))
      (ap2 RetainedTaylorEvaluationName.nameF s (RetainedTaylorEvaluationName.data q ordinal J z))
      (comparisonCostWithTail q R E Tcost) (unit s) := by
  let H := RawCharacterPrunedSampling.shortCutoff q t
  let c := rootClock q J k
  have raw := RawCharacterPrunedSampling.name_against_prefix s t q ordinal c K p a b tpos tneg den R
    hRaw hst hStart hRoot hK hp
  exact observation_against_taylor_of_prefix q ordinal J s k H z K p a b tpos tneg den _ _ E Tcost
    hTaylor hk raw hTaylorFold hRows

theorem names_against_common_rows_of_taylor_prefix (q ordinal J s k t z K p a b tpos tneg den R E : PTm n)
    (hRaw : Γ ⊢[PRAAx] RawCharacterCauchyName.source q ordinal a b tpos tneg den R)
    (hTaylor : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J z)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hst : Γ ⊢[PRAAx] le s t)
    (hStart : Γ ⊢[PRAAx] le R (RawCharacterPrunedSampling.shortCutoff q t))
    (hTaylorFold : Γ ⊢[PRAAx] taylorPrefixDistance q ordinal J s k (RawCharacterPrunedSampling.shortCutoff q t) z)
    (hRoot : Γ ⊢[PRAAx] le
      (CharacterRootPhaseCutoffs.phasePrecisionFloor
        (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)))
      (rootClock q J k))
    (hK : Γ ⊢[PRAAx] le (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)) K)
    (hp : Γ ⊢[PRAAx] le (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)) p)
    (hRows : Γ ⊢[PRAAx] weightRows (RawCharacterPrunedSampling.shortCutoff q t) K p a b tpos tneg den
      (anchor J) (logClock q J k) (pred (termCountFor q J k)) z E
      (unit (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)))) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterGrowingWeightName.nameF s (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R))
      (ap2 RetainedTaylorEvaluationName.nameF s (RetainedTaylorEvaluationName.data q ordinal J z))
      (comparisonCost q R E) (unit s) :=
  names_against_common_rows_with_tail q ordinal J s k t z K p a b tpos tneg den R E (pw (num 3) (num 8))
    hRaw hTaylor hk hst hStart hTaylorFold hRoot hK hp hRows

/-- Combine the two short-prefix comparisons at a common original
geometric cutoff. Each side retains its original Cauchy program. -/
theorem names_against_common_rows (q ordinal J s k t z K p a b tpos tneg den R E : PTm n)
    (hRaw : Γ ⊢[PRAAx] RawCharacterCauchyName.source q ordinal a b tpos tneg den R)
    (hTaylor : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J z)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (hz : Γ ⊢[PRAAx] bounded z one one)
    (hst : Γ ⊢[PRAAx] le s t)
    (hStart : Γ ⊢[PRAAx] le R (RawCharacterPrunedSampling.shortCutoff q t))
    (hCut : Γ ⊢[PRAAx] le (RawCharacterPrunedSampling.shortCutoff q t)
      (NonprincipalTaylorCoefficientProgram.cutoff q J (coefficientPrecisionFor q J k)))
    (hPay : Γ ⊢[PRAAx] le (termCountFor q J k*unit s) (RawCharacterPrunedSampling.shortCutoff q t))
    (hRoot : Γ ⊢[PRAAx] le
      (CharacterRootPhaseCutoffs.phasePrecisionFloor
        (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)))
      (rootClock q J k))
    (hK : Γ ⊢[PRAAx] le (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)) K)
    (hp : Γ ⊢[PRAAx] le (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)) p)
    (hRows : Γ ⊢[PRAAx] weightRows (RawCharacterPrunedSampling.shortCutoff q t) K p a b tpos tneg den
      (anchor J) (logClock q J k) (pred (termCountFor q J k)) z E
      (unit (RawCharacterPrunedSampling.inputPrecision s (RawCharacterPrunedSampling.shortCutoff q t)))) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 RawCharacterGrowingWeightName.nameF s (RawCharacterGrowingWeightName.data q ordinal a b tpos tneg den R))
      (ap2 RetainedTaylorEvaluationName.nameF s (RetainedTaylorEvaluationName.data q ordinal J z))
      (comparisonCost q R E) (unit s) := by
  let H := RawCharacterPrunedSampling.shortCutoff q t
  have hH : Γ ⊢[PRAAx] le one H :=
    Common.one_le_mul _ _ hRaw.andE₁ (unit_positive (two*t))
  have hphase : Γ ⊢[PRAAx] le (CharacterRootPhaseCutoffs.phasePrecisionFloor s) (RetainedTaylorEvaluationName.clock s) :=
    le_of_eq_add (d := num 17) (by unfold RetainedTaylorEvaluationName.clock CharacterRootPhaseCutoffs.phasePrecisionFloor; ipra_ring)
  have taylor : Γ ⊢[PRAAx] taylorPrefixDistance q ordinal J s k H z :=
    RetainedTaylorPrunedSampling.scheduled_short_cutoff_sampling q ordinal J k s z H
      hTaylor.andE₁ hTaylor.andE₂.andE₁ (le_trans hphase hk) hz hH hCut hPay
  exact names_against_common_rows_of_taylor_prefix q ordinal J s k t z K p a b tpos tneg den R E
    hRaw hTaylor hk hst hStart taylor hRoot hK hp hRows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExponentialFoldComparison
