import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPoleCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalAllCoefficientPerturbation

/-! The corrected Taylor table uses the original coefficient index,
cutoff, and logarithm clocks. Its actual Horner value stays close to
the original principal schedule on the full report disk. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalAllCoefficientPerturbation (coefficientErrors evaluation_bound)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor strictBinaryLength
  subst_termCountFor subst_coefficientPrecisionFor)
open PrincipalTaylorCoefficientProgram (scheduledCoefficient)
open PrincipalTaylorScheduledTable
  (scheduledTable scheduled_table_at scheduled_length scheduled_lookup subst_scheduledTable)
open PrincipalTaylorPoleCorrection (correctedCoefficient corrected_coefficient_error subst_correctedCoefficient)
open GeneratedVertexNormSamples (principalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correctedCoefficientF : PR 4 :=
  PTm.toPR (correctedCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)

def correctedTable (q J k : PTm n) : PTm n :=
  GaussianTaylorRows.table correctedCoefficientF (termCountFor q J k) q J (coefficientPrecisionFor q J k)

ipra_subst correctedTable [GaussianTaylorRows.subst_table,subst_termCountFor,subst_coefficientPrecisionFor]

theorem corrected_coefficient_at (q J s j : PTm n) :
    Γ ⊢[PRAAx] ConciseIPRA.PTm.app correctedCoefficientF ![q,J,s,j] ≐ correctedCoefficient q J s j := by
  unfold correctedCoefficientF
  refine (toPR_eq (Γ := Γ) (correctedCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)
    ![q,J,s,j]).eqTrans ?_
  rw [subst_correctedCoefficient]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem corrected_lookup (q J k i : PTm n) (hi : Γ ⊢[PRAAx] lt i (termCountFor q J k)) :
    Γ ⊢[PRAAx] entry (correctedTable q J k) i ≐
      correctedCoefficient q J (coefficientPrecisionFor q J k) (monus (termCountFor q J k) (succ i)) :=
  (GaussianTaylorRows.lookup _ _ _ _ _ _ hi).eqTrans (corrected_coefficient_at _ _ _ _)

theorem table_errors (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coefficientErrors (correctedTable q J k) (scheduledTable q J k) (pred (termCountFor q J k))
      one (unit (succ (coefficientPrecisionFor q J k))) := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let N := termCountFor (sh q) (sh J) (sh k)
  let Δ := le i (pred N) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have hN : Δ ⊢[PRAAx] N ≐ succ (pred N) :=
    Common.pos_of_one_le (termCountFor_positive (sh q) (sh J) (sh k))
  have hi : Δ ⊢[PRAAx] lt i N := lt_congr (.eqRefl _) hN.eqSymm (Order.lt_succ_of_le Prf.hyp0)
  simpa only [Δ,sh,i,N,Syn.shift,subst_termCountFor,subst_coefficientPrecisionFor,subst_correctedTable,
    subst_scheduledTable,PTm.subst_pred,subst_unit,one,ConciseIPRA.PTm.subst_zero,ConciseIPRA.PTm.subst_succ] using
    distance_congr (corrected_lookup (sh q) (sh J) (sh k) i hi).eqSymm
      (scheduled_lookup (sh q) (sh J) (sh k) i hi).eqSymm (.eqRefl _) (.eqRefl _)
      (corrected_coefficient_error (sh q) (sh J) (coefficientPrecisionFor (sh q) (sh J) (sh k)) _ hs)

/-- The original coefficient schedule pays for evaluating all finite
pole-correction coefficients together at every query in the report disk. -/
theorem scheduled_value_error (q J k z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (correctedTable q J k) z) (principalValue q J k z)
      one (unit (succ k)) := by
  let N := termCountFor q J k
  let P := pred N
  let R := succ (anchor J)
  let W := succ N*pw R N
  let l := strictBinaryLength W
  let s := coefficientPrecisionFor q J k
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have len : Γ ⊢[PRAAx] N ≐ succ P := Common.pos_of_one_le (termCountFor_positive q J k)
  have hC : Γ ⊢[PRAAx] length (correctedTable q J k) ≐ succ P :=
    (GaussianTaylorRows.table_length _ _ _ _ _).eqTrans len
  have hD : Γ ⊢[PRAAx] length (scheduledTable q J k) ≐ succ P := (scheduled_length q J k).eqTrans len
  have err := evaluation_bound _ _ z P R one (unit (succ s)) hC hD hR (unit_positive _) (table_errors q J k hq) hz
  have hP : Γ ⊢[PRAAx] le P N :=
    le_congr (.eqRefl _) len.eqSymm (le_succ_self P)
  have hW : Γ ⊢[PRAAx] le (succ P*pw R P) W :=
    le_mul_mono (le_congr len (.eqRefl _) (le_succ_self N)) (pw_le_pw_exp hR hP)
  have hBin : Γ ⊢[PRAAx] le W (unit l) :=
    le_trans (le_trans (Common.le_add_monus W one) (add_le_add_right _ Common.one_le_two))
      (GaussianRootSchedule.binary_length_correct _).andE₁
  have hUnit : Γ ⊢[PRAAx] le (unit (succ k)*unit l) (unit (succ s)) :=
    le_congr (pw_add two (succ k) l) (.eqRefl _) (pw_le_pw_exp Common.one_le_two (le_succ_self s))
  have pay : Γ ⊢[PRAAx] le (succ P*pw R P*one*unit (succ k)) (one*unit (succ s)) :=
    le_congr (by dsimp only [P,R]; ipra_ring) (one_mul _).eqSymm
      (le_trans (mul_le_mul_left (unit (succ k)) (le_trans hW hBin)) hUnit)
  have read : Γ ⊢[PRAAx] principalValue q J k z ≐ evaluate (scheduledTable q J k) z := by
    change Γ ⊢[PRAAx] evaluate (PTm.app PrincipalTaylorScheduledTable.scheduledTableF ![q,J,k]) z ≐
      evaluate (scheduledTable q J k) z
    ipra_congr (evaluate (var 0) (var 1) : PTm 2) with [scheduled_table_at q J k,.eqRefl z]
  exact distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive _) pay err)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleTable
