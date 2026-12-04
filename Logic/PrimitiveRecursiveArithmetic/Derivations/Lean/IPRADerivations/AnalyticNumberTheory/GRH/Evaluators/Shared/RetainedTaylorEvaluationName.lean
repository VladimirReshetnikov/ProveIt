import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorOuterBound
import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName

/-!
# Gaussian point name for the literal varying-degree Taylor evaluation

An observation runs the original scheduled coefficient table and its
Horner evaluation at a fixed centered rational query. The common
fixed shift in the degree schedule pays the finite comparison budget.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorEvaluationName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_from_later_observations)
open GaussianRationalHorner (canonical evaluate horner_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GeneratedExponentTables (block count subst_count)
open NonprincipalExponentTaylorTable (scheduledTable)
open NonprincipalTaylorCoefficientCauchy (cauchyBudget)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedTaylorHornerRefinement (tableAt)
open RetainedTaylorScheduledDegreeRefinement (comparisonBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The packet is retained at its positive modulus, and the canonical
centered query lies in the report inner disk. -/
def source (q b J z : PTm n) : Fm PTm n :=
  (q ≐ succ (pred q)) ⋏ (lt b (count q) ⋏ (canonical z ⋏ bounded z (innerNumerator J) (num 128)))

/-- The literal scheduled evaluation at degree stage k. -/
def scheduled (q b J k z : PTm n) : PTm n :=
  evaluate (tableAt q b J k (coefficientPrecisionFor q J k)) z

/-- The phase floor costs 526 and the fixed comparison numerator
is paid by another 17 units of precision. -/
def clock (s : PTm n) : PTm n := s+num 543

def sample (s q b J z : PTm n) : PTm n := scheduled q b J (clock s) z

ipra_subst source [subst_count,subst_lt,RetainedTaylorDegreeBudget.subst_innerNumerator]
ipra_subst scheduled
ipra_subst clock
ipra_subst sample

/-- The table used by the point name is the original scheduled table,
including both its original coefficient clock and its original degree. -/
theorem scheduled_at (q b J k z : PTm n) :
    let T := entry (block q) b
    Γ ⊢[PRAAx] scheduled q b J k z ≐ evaluate (scheduledTable (sndT T) q (fstT T) J k) z :=
  .eqRefl _

theorem scheduled_canonical (q b J k z : PTm n) : Γ ⊢[PRAAx] canonical (scheduled q b J k z) :=
  horner_canonical _ _ _

theorem clock_cofinal (s : PTm n) : Γ ⊢[PRAAx] le s (clock s) := le_add_right _ _

private theorem clock_floor (s : PTm n) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (s+num 17)) (clock s) :=
  le_congr (by unfold phasePrecisionFloor clock; ipra_ring) (.eqRefl _) (le_refl (clock s))

private theorem cauchy_budget_with_unit : Γ ⊢[PRAAx] le ((cauchyBudget : PTm n)+one) (unit (num 16)) := by
  refine le_of_eq_add (d := num 6482) ?_
  have h₂ : Γ ⊢[PRAAx] pw two (num 16) ≐ num 65536 := pw_numeral 2 16
  have h₃ : Γ ⊢[PRAAx] pw (num 3) (num 8) ≐ num 6561 := pw_numeral 3 8
  unfold cauchyBudget productBudget unit
  apply deriveNat
  simp only [LeanProofs.IPRA.Q.mk_add,LeanProofs.IPRA.Q.mk_mul,map_add,map_mul]
  rw [natEq h₂,natEq h₃]
  ipra_simps
  ring

private theorem budget_le : Γ ⊢[PRAAx] le (comparisonBudget : PTm n) (unit (num 17)) := by
  have hb := cauchy_budget_with_unit (Γ := Γ)
  have hb' := le_trans (le_add_right (cauchyBudget : PTm n) one) hb
  have add := add_le_add₂ hb' hb
  exact le_congr (by unfold comparisonBudget; ipra_ring)
    ((by ipra_ring : Γ ⊢[PRAAx] unit (num 16)+unit (num 16) ≐ unit (num 16)*two).eqTrans
      (pw_succ two (num 16)).eqSymm) add

/-- An original evaluation at any stage past the requested clock is
within the requested dyadic radius of the name sample. -/
theorem later_observation (s k q b J z : PTm n) (h : Γ ⊢[PRAAx] source q b J z)
    (hk : Γ ⊢[PRAAx] le (clock s) k) :
    Γ ⊢[PRAAx] distanceBounded (scheduled q b J k z) (sample s q b J z) one (unit s) := by
  have bound := RetainedTaylorOuterBound.scheduled_degree_refinement q b J (clock s) k (s+num 17) z
    h.andE₁ h.andE₂.andE₁ (clock_floor s) hk h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂
  have scale : Γ ⊢[PRAAx] unit (s+num 17) ≐ unit s*unit (num 17) := pw_add two s (num 17)
  have pay : Γ ⊢[PRAAx] le (comparisonBudget*unit s) (one*unit (s+num 17)) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (scale.eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right (unit s) budget_le)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (s+num 17)) (unit_positive s) pay bound

theorem later_sample (s t q b J z : PTm n) (h : Γ ⊢[PRAAx] source q b J z)
    (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] distanceBounded (sample t q b J z) (sample s q b J z) one (unit s) :=
  later_observation s (clock t) q b J z h (add_le_add_right (num 543) hst)

def data (q b J z : PTm n) : PTm n := pairT (pairT q b) (pairT J z)

private def packed (s x : PTm n) : PTm n :=
  sample s (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))

/-- Primitive-recursive code for the varying-degree Taylor evaluation. -/
def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

ipra_subst data
ipra_subst packed

theorem sample_at (s q b J z : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF s (data q b J z) ≐ sample s q b J z := by
  let x := data q b J z
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have left : Γ ⊢[PRAAx] fstT x ≐ pairT q b := fst_pair _ _
  have right : Γ ⊢[PRAAx] sndT x ≐ pairT J z := snd_pair _ _
  refine run.eqTrans ?_
  unfold packed
  ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl _,(congrFst left).eqTrans (fst_pair _ _),(congrSnd left).eqTrans (snd_pair _ _),
      (congrFst right).eqTrans (fst_pair _ _),(congrSnd right).eqTrans (snd_pair _ _)]

theorem name_canonical (s q b J z : PTm n) :
    Γ ⊢[PRAAx] canonical (ap2 nameF s (data q b J z)) :=
  GaussianRationalHorner.canonical_congr (sample_at s q b J z)
    (scheduled_canonical q b J (clock s) z)

/-- The original scheduled evaluations form a fast Gaussian Cauchy
point at any canonical rational query in the report inner disk. -/
theorem name_pointCN (q b J z : PTm n) (h : Γ ⊢[PRAAx] source q b J z) :
    Γ ⊢[PRAAx] pointCN nameF (data q b J z) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  have hs : Δ ⊢[PRAAx] source (sh q) (sh b) (sh J) (sh z) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift
  have both := distance_from_later_observations
    (sample s (sh q) (sh b) (sh J) (sh z)) (sample t (sh q) (sh b) (sh J) (sh z)) s t
    (later_sample s t _ _ _ _ hs.wk Prf.hyp0) (later_sample t s _ _ _ _ hs.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,t,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh q) (sh b) (sh J) (sh z)).eqSymm
      (sample_at t (sh q) (sh b) (sh J) (sh z)).eqSymm (.eqRefl _) (.eqRefl _) both

theorem name_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (source (var 0) (var 1) (var 2) (var 3) ⟶ pointCN nameF (data (var 0) (var 1) (var 2) (var 3))) :=
  closeUniv 4 (.impI (name_pointCN _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorEvaluationName
