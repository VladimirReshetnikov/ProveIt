import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorQuarterCoefficientBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSplit
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDilation
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.GaussianEuclideanResidualRadius

/-! Every degree of the actual scheduled principal buffer fits one common outer-disk cap. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorUniformCoefficientBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanResidualRadius (coefficientBounds)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalAllCoefficientPerturbation (coefficient_error_at)
open GaussianRationalDistanceOrder
  (distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same norm_from_distance_same)
open GaussianRationalMetric (bounded)
open GaussianRationalPolynomialDilation (dilated dilated_lookup dilated_length subst_dilated)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power bound_congr bounded_power)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binary_length_correct)
open PrincipalTaylorActiveWeight (quarterScale)
open PrincipalTaylorCommonPoleTable (atSchedule commonClock lookup)
open PrincipalTaylorCoefficientProgram (cutoff)
open PrincipalTaylorPoleTable (correctedTable)
open PrincipalTaylorQuarterCoefficientBound (commonCoefficientCap common_scaled_bound quarter_disk subst_commonCoefficientCap)
open PrincipalTaylorScheduledTable (scheduledTable)
open PrincipalTaylorSplit (source subst_source)
open QuarticTaylorBudgets (anchor_positive coefficientPrecisionFor strictBinaryLength termCountFor termCountFor_positive
  subst_termCountFor)
open QuarticTaylorCoefficientProgram (anchor subst_anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cutoff_positive (J s : PTm n) : Γ ⊢[PRAAx] le one (cutoff J s) :=
  GaussianRationalHorner.positive_product _ _ (le_trans (anchor_positive J) (le_add_right _ _))
    (unit_positive (succ s))

private theorem power_paid (q J k j : PTm n) (hj : Γ ⊢[PRAAx] le j (termCountFor q J k)) :
    Γ ⊢[PRAAx] le (pw (anchor J) j) (unit (coefficientPrecisionFor q J k)) := by
  let A := anchor J
  let N := termCountFor q J k
  let W := succ N*pw (succ A) N
  have p : Γ ⊢[PRAAx] le (pw A j) (pw (succ A) N) :=
    le_trans (pw_le_pw_exp (anchor_positive J) hj) (pw_le_pw N (le_succ_self A))
  have w : Γ ⊢[PRAAx] le (pw (succ A) N) W :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw (succ A) N) (Common.one_le_succ N))
  have size : Γ ⊢[PRAAx] le W (unit (strictBinaryLength W)) :=
    le_trans (le_trans (Common.le_add_monus W one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁
  exact le_trans p (le_trans w (le_trans size (unit_monotone (le_add_left _ _))))

def sourceCoefficientCap (q J : PTm n) : PTm n := num 5+commonCoefficientCap q J

ipra_subst sourceCoefficientCap [PTm.subst_num,subst_commonCoefficientCap]

def quarterTable (q J k : PTm n) : PTm n :=
  dilated (source q J k) (pred (termCountFor q J k)) (quarterScale J)

private theorem quarter_table_row (q J k i : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] le i (pred (termCountFor q J k))) :
    Γ ⊢[PRAAx] bounded (entry (quarterTable q J k) i) (sourceCoefficientCap q J) one := by
  let A := anchor J
  let N := termCountFor q J k
  let d := pred N
  let j := monus d i
  let s := coefficientPrecisionFor q J k
  let H := cutoff J s
  let P := commonClock q J k
  let R := quarterScale J
  let V := power R j
  let C := source q J k
  let X := entry (atSchedule q J k) i
  let Y := entry (correctedTable q J k) i
  let U := entry C i
  have hs : Γ ⊢[PRAAx] le one (unit s) := unit_positive s
  have paid := PrincipalTaylorCommonPoleTable.table_errors_paid q J k hq
  have first := coefficient_error_at _ _ d (num 4) (unit s) i paid hi
  have second := coefficient_error_at _ _ d one (unit (succ s)) i (PrincipalTaylorPoleTable.table_errors q J k hq) hi
  have combined := distance_triangle_same X Y U (num 4) one (unit s) hs first
    (distance_radius_mono_den hs (unit_monotone (le_succ_self s)) second)
  have powerCap := bound_congr (Γ := Γ) (.eqRefl (power R j)) (.eqRefl _) (pw_base_one j)
    (bounded_power R A one j (le_refl one)
      (PrincipalTaylorCommonCutoff.report_integral_radius_at 3 J R (quarter_disk J)))
  have scaled := distance_mul_left_one hs powerCap combined
  have hN := Common.pos_of_one_le (termCountFor_positive (Γ := Γ) q J k)
  have hj := le_trans (Common.monus_le_self d i) (le_congr (.eqRefl _) hN.eqSymm (le_succ_self d))
  have spend : Γ ⊢[PRAAx] le ((pw A j*(num 4+one))*one) (num 5*unit s) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 5) (power_paid q J k j hj))
  have close := distance_radius_mono _ _ _ _ _ _ hs (le_refl one) spend scaled
  have hfold := common_scaled_bound q J H P j hq (cutoff_positive J s)
  have common := bound_congr (qmul_congr (.eqRefl V) (lookup q H P A d i hi)).eqSymm
    (.eqRefl _) (.eqRefl _) hfold
  have live := norm_from_distance_same (le_refl one) (distance_symmetric _ _ _ _ (le_refl one) close) common
  have read := (dilated_lookup C d R i hi).eqTrans (qmul_commutative U V)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) live

/-- The uniform coefficient cap applies to all live storage rows of
the actual scheduled polynomial, at every Taylor stage. -/
theorem source_coefficients_bounded (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coefficientBounds (quarterTable q J k) (sourceCoefficientCap q J) := by
  let D := quarterTable q J k
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (sh D)) :: Γ.map Fm.shift
  have e : sh D = quarterTable (sh q) (sh J) (sh k) := by
    simp only [sh,D,quarterTable,Syn.shift,subst_dilated,subst_source,PTm.subst_pred,subst_termCountFor,
      quarterScale,NonprincipalOuterExponentialStep.outerScaleAt,RationalGaussianEmbedding.subst_embed,
      RationalCubeMidpoint.subst_fraction,PTm.subst_num,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,subst_anchor]
  have len : Δ ⊢[PRAAx] length (sh D) ≐ succ (pred (termCountFor (sh q) (sh J) (sh k))) := by
    rw [e]
    exact dilated_length _ _ _
  have hi := Common.le_of_lt_succ (lt_congr (.eqRefl _) len (Prf.hyp0 : Δ ⊢[PRAAx] lt i (length (sh D))))
  have row := quarter_table_row (sh q) (sh J) (sh k) i (Order.shift_one_le hq).wk hi
  change Δ ⊢[PRAAx] bounded (entry (sh D) i) (sh (sourceCoefficientCap q J)) one
  rw [e]
  simpa only [Δ,sh,Syn.shift,subst_sourceCoefficientCap] using row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorUniformCoefficientBound
