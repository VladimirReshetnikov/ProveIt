import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCoefficientCauchy
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorTable
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalAllCoefficientPerturbation

/-!
# Precision refinement of the original retained Taylor polynomial

Keep the actual table horizon and rational query fixed. The original
coefficient clock pays the full Horner amplification of the Cauchy error.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorHornerRefinement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GeneratedExponentTables (block count subst_block subst_count)
open NonprincipalExponentTaylorTable (packedCoefficientF pack packed_at_pack scheduledTable)
open QuarticTaylorBudgets
  (termCountFor strictBinaryLength coefficientPrecisionFor subst_termCountFor subst_coefficientPrecisionFor)
open QuarticTaylorCoefficientProgram (anchor)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open NonprincipalTaylorCoefficientCauchy (cauchyBudget scheduled_coefficient_cauchy)
open GaussianRationalAllCoefficientPerturbation (coefficientErrors evaluation_bound)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tableAt (q b J k s : PTm n) : PTm n :=
  let T := entry (block q) b
  GaussianTaylorRows.table packedCoefficientF (termCountFor q J k)
    (pack (sndT T) q (fstT T)) J s

ipra_subst tableAt [subst_block,subst_entry,NonprincipalExponentTaylorTable.subst_pack,
  GaussianTaylorRows.subst_table]

private theorem table_distance (q b J k s t v : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor v) s)
    (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] coefficientErrors (tableAt q b J k t) (tableAt q b J k s)
      (pred (termCountFor q J k)) cauchyBudget (unit v) := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let N := termCountFor (sh q) (sh J) (sh k)
  let Δ := le i (pred N) :: Γ.map Fm.shift
  have hqs : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [Δ,sh,Syn.shift,Fm.shift,Fm.subst_eq,PTm.subst_pred,ConciseIPRA.PTm.subst_succ]
      using hq.shift.wk
  have hbs : Δ ⊢[PRAAx] lt (sh b) (count (sh q)) := by
    simpa only [Δ,sh,Syn.shift,Fm.shift,subst_lt,subst_count] using hb.shift.wk
  have hss : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh v)) (sh s) := by
    simpa only [Δ,sh,Syn.shift,Fm.shift,subst_le,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
      using hs.shift.wk
  have hN : Δ ⊢[PRAAx] le one N :=
    QuarticTaylorBudgets.termCountFor_positive (sh q) (sh J) (sh k)
  have hi : Δ ⊢[PRAAx] lt i N :=
    lt_congr (.eqRefl _) (Common.pos_of_one_le hN).eqSymm (Order.lt_succ_of_le Prf.hyp0)
  let T := entry (block (sh q)) (sh b)
  let j := monus N (succ i)
  have hread (u : PTm n) : Δ ⊢[PRAAx] entry (tableAt (sh q) (sh b) (sh J) (sh k) (sh u)) i ≐
      NonprincipalExponentCoefficient.scheduledExponentCoefficient (sndT T) (sh q) (fstT T) (sh J) (sh u) j :=
    (GaussianTaylorRows.lookup _ _ _ _ _ _ hi).eqTrans (packed_at_pack _ _ _ _ _ _)
  simpa only [Δ,sh,Syn.shift,i,N,subst_termCountFor,PTm.subst_pred,subst_tableAt,
    GaussianCoefficientNameBounds.subst_unit,cauchyBudget,CharacterRootPhaseCutoffs.productBudget,
    pw,subst_ap2,PTm.subst_add,PTm.subst_mul,PTm.subst_num,two,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
    distance_congr (hread t).eqSymm (hread s).eqSymm (.eqRefl _) (.eqRefl _)
      (scheduled_coefficient_cauchy (sh q) (sh b) (sh J) (sh s) (sh t) j (sh v) hqs hbs hss
        (Order.shift_le hst).wk)

/-- Raising the common coefficient precision changes the original scheduled
polynomial by at most the Cauchy constant times the requested dyadic unit
at every query of radius at most the report anchor plus one. -/
theorem scheduled_evaluation_refinement (q b J k t v z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k)
    (ht : Γ ⊢[PRAAx] le (coefficientPrecisionFor q J k) t)
    (hz : Γ ⊢[PRAAx] bounded z (succ (anchor J)) one) :
    let T := entry (block q) b
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (tableAt q b J k t) z) (evaluate (scheduledTable (sndT T) q (fstT T) J k) z)
      cauchyBudget (unit v) := by
  let N := termCountFor q J k
  let U := succ (anchor J)
  let P := pred N
  let s := coefficientPrecisionFor q J k
  let W := succ N*pw U N
  let l := strictBinaryLength W
  let u := v+l
  let C : PTm n := cauchyBudget
  have hN := QuarticTaylorBudgets.termCountFor_positive (Γ := Γ) q J k
  have hU : Γ ⊢[PRAAx] le one U := Common.one_le_succ _
  have hpos := Common.pos_of_one_le hN
  have hP : Γ ⊢[PRAAx] le P N := le_congr (.eqRefl _) hpos.eqSymm (le_succ_self P)
  have hfloor : Γ ⊢[PRAAx] le (phasePrecisionFloor u) s := by
    have same : Γ ⊢[PRAAx] phasePrecisionFloor v+l ≐ phasePrecisionFloor u := by
      dsimp only [phasePrecisionFloor,u]
      ipra_ring
    exact le_congr same (.eqRefl _)
      (le_trans (add_le_add_right l hk) (add_le_add_right l (le_succ_self k)))
  have hlen (a : PTm n) : Γ ⊢[PRAAx] length (tableAt q b J k a) ≐ succ P :=
    (GaussianTaylorRows.table_length _ _ _ _ _).eqTrans hpos
  have error := evaluation_bound _ _ z P U C (unit u) (hlen t) (hlen s) hU (unit_positive u)
    (table_distance q b J k s t u hq hb hfloor ht) hz
  have hmul : Γ ⊢[PRAAx] le (succ P*pw U P) W :=
    AnalyticNumberTheory.PhiLower.le_mul_mono (le_congr hpos (.eqRefl _) (le_succ_self N)) (pw_le_pw_exp hU hP)
  have hbin : Γ ⊢[PRAAx] le W (unit l) :=
    le_trans (le_trans (Common.le_add_monus W one) (add_le_add_right _ Common.one_le_two))
      (GaussianRootSchedule.binary_length_correct _).andE₁
  have hrad : Γ ⊢[PRAAx] le (succ P*pw U P*C*unit v) (C*unit u) :=
    le_congr (by ipra_ring) (congrMul (.eqRefl C) (pw_add two v l).eqSymm)
      (mul_le_mul_left C (mul_le_mul_left (unit v) (le_trans hmul hbin)))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive u) (unit_positive v) hrad error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorHornerRefinement
