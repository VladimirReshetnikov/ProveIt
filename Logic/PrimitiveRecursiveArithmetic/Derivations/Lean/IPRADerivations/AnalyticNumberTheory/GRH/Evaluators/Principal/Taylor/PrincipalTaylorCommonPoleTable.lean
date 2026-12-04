import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.RightGridVertexMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonClock
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPoleTable

/-! The original scheduled principal Horner value is close to its
pole-corrected table evaluated at the common logarithm clock and at
the very same cutoff, degree, and centered query. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonPoleTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalAllCoefficientPerturbation (coefficientErrors coefficient_error_at evaluation_bound)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open QuarticTaylorCoefficientProgram (anchor subst_anchor logStage logCost subst_logStage)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor strictBinaryLength
  subst_termCountFor subst_coefficientPrecisionFor anchor_positive)
open PrincipalTaylorCoefficientProgram (cutoff headStage subst_cutoff subst_headStage)
open PrincipalTaylorCommonClock
  (commonCoefficient retimingCost subst_commonCoefficient subst_retimingCost corrected_coefficient_retimed_paid)
open PrincipalTaylorPoleTable (correctedTable subst_correctedTable corrected_lookup scheduled_value_error)
open GeneratedVertexNormSamples (principalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commonClock (q J k : PTm n) : PTm n :=
  let s := coefficientPrecisionFor q J k
  logStage (cutoff J s) (pred (termCountFor q J k)) (headStage J s)

ipra_subst commonClock [subst_coefficientPrecisionFor,subst_cutoff,subst_termCountFor,subst_logStage,subst_headStage]

private theorem binary_length_le {x y : PTm n} (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (binaryLength x) (binaryLength y) := by
  refine .orE (lt_or_le (binaryLength y) (binaryLength x)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal x (binaryLength y) Prf.hyp0)
    (le_trans h.wk (binary_length_correct y).andE₁))

private theorem log_stage_mono (N s j d : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] le (logStage N j s) (logStage N d s) :=
  add_le_add_left _ (binary_length_le (le_mul_mono (mul_le_mul_left N hj) (pw_le_pw_exp hN hj)))

/-- Every degree, including the preceding coefficient in the
regularizing linear factor, is paid by the common clock. -/
theorem clock_paid (q J k j : PTm n) (hj : Γ ⊢[PRAAx] le j (pred (termCountFor q J k))) :
    let s := coefficientPrecisionFor q J k
    Γ ⊢[PRAAx] le (logStage (cutoff J s) j (headStage J s)) (commonClock q J k) ⋏
      le (logStage (cutoff J s) (monus j one) (headStage J s)) (commonClock q J k) := by
  let s := coefficientPrecisionFor q J k
  let N := cutoff J s
  let d := pred (termCountFor q J k)
  have hN : Γ ⊢[PRAAx] le one N :=
    GaussianRationalHorner.positive_product _ _ (le_trans (anchor_positive J) (le_add_right _ _))
      (unit_positive (succ s))
  exact .andI (log_stage_mono N (headStage J s) j d hN hj)
    (log_stage_mono N (headStage J s) (monus j one) d hN (le_trans (Common.monus_le_self j one) hj))

def coefficientF : PR 4 :=
  PTm.toPR (commonCoefficient (var 0) (fstT (var 2)) (sndT (var 2)) (var 1) (var 3) : PTm 4)

-- The original anchor, cutoff and degree are parameters of this finite table.
def table (q N p a d : PTm n) : PTm n :=
  GaussianTaylorRows.table coefficientF (succ d) q a (pairT N p)

ipra_subst table [GaussianTaylorRows.subst_table]

def atSchedule (q J k : PTm n) : PTm n :=
  table q (cutoff J (coefficientPrecisionFor q J k)) (commonClock q J k) (anchor J) (pred (termCountFor q J k))

ipra_subst atSchedule [subst_cutoff,subst_coefficientPrecisionFor,subst_anchor,subst_termCountFor,PTm.subst_pred]

theorem coefficient_at (q N p a j : PTm n) :
    Γ ⊢[PRAAx] ConciseIPRA.PTm.app coefficientF ![q,a,pairT N p,j] ≐ commonCoefficient q N p a j := by
  unfold coefficientF
  refine (toPR_eq (Γ := Γ)
    (commonCoefficient (var 0) (fstT (var 2)) (sndT (var 2)) (var 1) (var 3) : PTm 4)
    ![q,a,pairT N p,j]).eqTrans ?_
  simp only [subst_commonCoefficient,subst_fstT,subst_sndT,Syn.subst_var]
  ipra_congr (commonCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,fst_pair N p,snd_pair N p,.eqRefl a,.eqRefl j]

theorem lookup (q N p a d i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (table q N p a d) i ≐ commonCoefficient q N p a (monus d i) := by
  have ret := (GaussianTaylorRows.lookup coefficientF (succ d) q a (pairT N p) i
    (Order.lt_succ_of_le hi)).eqTrans (coefficient_at q N p a (monus (succ d) (succ i)))
  refine ret.eqTrans ?_
  ipra_congr (commonCoefficient (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl q,.eqRefl N,.eqRefl p,.eqRefl a,succ_monus_succ d i]

theorem table_length (q N p a d : PTm n) :
    Γ ⊢[PRAAx] length (table q N p a d) ≐ succ d := GaussianTaylorRows.table_length _ _ _ _ _

theorem table_errors_paid (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coefficientErrors (atSchedule q J k) (correctedTable q J k) (pred (termCountFor q J k))
      (num 4) (unit (coefficientPrecisionFor q J k)) := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let M := termCountFor (sh q) (sh J) (sh k)
  let d := pred M
  let j := monus d i
  let s := coefficientPrecisionFor (sh q) (sh J) (sh k)
  let N := cutoff (sh J) s
  let P := commonClock (sh q) (sh J) (sh k)
  let Δ := le i d :: Γ.map Fm.shift
  have hq1 : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have hd : Δ ⊢[PRAAx] M ≐ succ d := Common.pos_of_one_le (termCountFor_positive (sh q) (sh J) (sh k))
  have hi : Δ ⊢[PRAAx] le i d := Prf.hyp0
  have hi' := lt_congr (.eqRefl _) hd.eqSymm (Order.lt_succ_of_le hi)
  have hc := clock_paid (sh q) (sh J) (sh k) j (Common.monus_le_self d i : Δ ⊢[PRAAx] le j d)
  have old : Δ ⊢[PRAAx] entry (correctedTable (sh q) (sh J) (sh k)) i ≐
      PrincipalTaylorPoleCorrection.correctedCoefficient (sh q) (sh J) s j := by
    refine (corrected_lookup (sh q) (sh J) (sh k) i hi').eqTrans ?_
    have idx := (congrMonus hd (.eqRefl _)).eqTrans (succ_monus_succ d i)
    ipra_congr (PrincipalTaylorPoleCorrection.correctedCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl (sh q),.eqRefl (sh J),.eqRefl s,idx] using [PrincipalTaylorPoleCorrection.subst_correctedCoefficient]
  have row : Δ ⊢[PRAAx] entry (atSchedule (sh q) (sh J) (sh k)) i ≐
      commonCoefficient (sh q) N P (anchor (sh J)) j := lookup (sh q) N P (anchor (sh J)) d i hi
  have e := distance_congr row.eqSymm old.eqSymm (.eqRefl _) (.eqRefl _)
    (corrected_coefficient_retimed_paid (sh q) (sh J) s j P (Common.pos_of_one_le hq1) hc.andE₁ hc.andE₂)
  simpa only [sh,i,M,d,s,Δ,Syn.shift,subst_atSchedule,subst_correctedTable,PTm.subst_pred,
    subst_termCountFor,subst_coefficientPrecisionFor,subst_unit,PTm.subst_num,subst_anchor] using e

theorem table_errors (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coefficientErrors (atSchedule q J k) (correctedTable q J k) (pred (termCountFor q J k))
      (retimingCost (anchor J)) (unit (coefficientPrecisionFor q J k)) := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let d := pred (termCountFor (sh q) (sh J) (sh k))
  let S := unit (coefficientPrecisionFor (sh q) (sh J) (sh k))
  let C := retimingCost (anchor (sh J))
  let Δ := le i d :: Γ.map Fm.shift
  have hq1 : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have cost : Δ ⊢[PRAAx] le (num 4) C := by
    unfold C retimingCost
    ipra_le 2*sl (zero_le (monus (anchor (sh J)) one))
  have paid := table_errors_paid (sh q) (sh J) (sh k) hq1
  have one := coefficient_error_at _ _ d (num 4) S i paid Prf.hyp0
  simpa only [Δ,sh,i,d,S,C,Syn.shift,subst_atSchedule,subst_correctedTable,PTm.subst_pred,
    subst_termCountFor,subst_coefficientPrecisionFor,subst_unit,subst_retimingCost,subst_anchor] using
    GaussianRationalDistanceOrder.distance_radius_mono_same (unit_positive _) cost one

theorem scheduled_retimed_error_paid (q J k z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (atSchedule q J k) z) (principalValue q J k z)
      (num 5) (unit (succ k)) := by
  let M := termCountFor q J k
  let d := pred M
  let R := succ (anchor J)
  let W := succ M*pw R M
  let l := strictBinaryLength W
  let s := coefficientPrecisionFor q J k
  let C : PTm n := num 4
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hm : Γ ⊢[PRAAx] M ≐ succ d := Common.pos_of_one_le (termCountFor_positive q J k)
  have hC : Γ ⊢[PRAAx] length (atSchedule q J k) ≐ succ d := table_length _ _ _ _ _
  have hD : Γ ⊢[PRAAx] length (correctedTable q J k) ≐ succ d :=
    (GaussianTaylorRows.table_length _ _ _ _ _).eqTrans hm
  have err := evaluation_bound _ _ z d R C (unit s) hC hD hR (unit_positive _) (table_errors_paid q J k hq) hz
  have hd : Γ ⊢[PRAAx] le d M := le_congr (.eqRefl _) hm.eqSymm (le_succ_self d)
  have hW : Γ ⊢[PRAAx] le (succ d*pw R d) W :=
    le_mul_mono (le_congr hm (.eqRefl _) (le_succ_self M)) (pw_le_pw_exp hR hd)
  have hBin : Γ ⊢[PRAAx] le W (unit l) :=
    le_trans (le_trans (Common.le_add_monus W one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁
  have pay : Γ ⊢[PRAAx] le (succ d*pw R d*C*unit (succ k)) (C*unit s) :=
    le_congr (by ipra_ring) (congrMul (.eqRefl C) (pw_add two (succ k) l).eqSymm)
      (mul_le_mul_left C (mul_le_mul_left (unit (succ k)) (le_trans hW hBin)))
  have study := distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _) pay err
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold C; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive _) study (scheduled_value_error q J k z hq hz))

theorem scheduled_retimed_error (q J k z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (atSchedule q J k) z) (principalValue q J k z)
      (retimingCost (anchor J)+one) (unit (succ k)) := by
  have cost : Γ ⊢[PRAAx] le (num 5) (retimingCost (anchor J)+one) := by
    unfold retimingCost
    ipra_le 2*sl (zero_le (monus (anchor J) one))
  exact GaussianRationalDistanceOrder.distance_radius_mono_same (unit_positive _) cost
    (scheduled_retimed_error_paid q J k z hq hz)

/-- The retiming cost at the exact original scorer stage fits inside
`5/(8D)`, independently of the size of the integral Taylor anchor. -/
theorem scorer_retimed_error (q J D z : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one) :
    let k := PrincipalRightGridFormula.samplingPrecisionT D
    Γ ⊢[PRAAx] distanceBounded (evaluate (atSchedule q J k) z) (principalValue q J k z)
      (num 5) (num 8*D) := by
  let k := PrincipalRightGridFormula.samplingPrecisionT D
  have budget : Γ ⊢[PRAAx] le (num 8*D) (unit (succ k)) :=
    le_congr (by ipra_ring) (pw_succ two k).eqSymm
      (mul_le_mul_right two (RightGridVertexMargin.sampling_precision_payment D))
  have positive := Common.one_le_mul (num 8) D (Common.one_le_succ (num 7)) hD
  exact distance_radius_mono_den positive budget (scheduled_retimed_error_paid q J k z hq hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCommonPoleTable
