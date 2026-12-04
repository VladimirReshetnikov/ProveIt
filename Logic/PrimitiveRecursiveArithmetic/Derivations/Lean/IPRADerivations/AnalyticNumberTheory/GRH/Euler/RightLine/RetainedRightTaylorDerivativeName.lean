import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightTaylorDerivativeCofinality

/-! The literal scheduled right-edge derivatives define a regular Gaussian name inside iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightTaylorDerivativeName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open ChangedLevelGridMesh (subst_centeredVertex)
open ChangedLevelPrimeFactor (subst_sampleCost)
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalDistanceOrder (distance_congr distance_from_later_observations)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (subst_binaryLength)
open GeneratedExponentTables (count subst_count)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterPrunedSampling (subst_stridedComparisonCost)
open RetainedFullReportEvaluatorAgreement (subst_comparisonCost)
open RetainedRightScheduledEulerCofinality (reserve)
open RetainedRightStridedSchedule (stage)
open RetainedRightTaylorDerivativeCofinality (derivativeClock derivatives_at_later_clocks)
open RetainedRightTaylorDerivativeStability (derivative subst_derivative)
open RetainedTaylorDegreeBudget (subst_magnitude subst_outerNumerator)
open RetainedTaylorEvaluationName (clock subst_clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original live character packet and a vertex with a forward
step in the right edge, with its original Taylor disk bound. -/
def source (q o J S H j : PTm n) : Fm PTm n :=
  (le one q ⋏ lt o (count q)) ⋏ (le one S ⋏ lt j (two*(S*H)) ⋏ le H (J+num 8))

/-- An observation uses the same original derivative stage as the
cofinal Taylor-to-Euler comparison. -/
def sample (s q o J S H j : PTm n) : PTm n :=
  derivative q o J (derivativeClock s q J S H) (centeredVertex J S H (two*S) j)

ipra_subst source [subst_count,one,two,PTm.subst_succ,PTm.subst_zero,PTm.subst_num]
ipra_subst reserve [subst_sampleCost,subst_binaryLength,subst_stridedComparisonCost,subst_comparisonCost,
  subst_magnitude,subst_outerNumerator,PTm.subst_num]
ipra_subst stage [PTm.subst_num]
ipra_subst derivativeClock [subst_reserve,subst_stage,subst_clock]
ipra_subst sample [subst_derivative,subst_centeredVertex,subst_derivativeClock,two,PTm.subst_succ,PTm.subst_zero]

theorem derivative_clock_mono (s t q J S H : PTm n) (h : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] le (derivativeClock s q J S H) (derivativeClock t q J S H) := by
  unfold derivativeClock clock stage reserve
  exact add_le_add_right (num 543) (mul_le_mul_left (num 8)
    (add_le_add_right _ (add_le_add_right (num 32) h)))

theorem sample_later (s t q o J S H j : PTm n) (h : Γ ⊢[PRAAx] source q o J S H j)
    (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] distanceBounded (sample t q o J S H j) (sample s q o J S H j) one (unit s) :=
  derivatives_at_later_clocks s q o J (derivativeClock t q J S H) (derivativeClock s q J S H) S H j
    (Common.pos_of_one_le h.andE₁.andE₁) h.andE₁.andE₂ h.andE₂.andE₁ h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂
    (derivative_clock_mono s t q J S H hst) (le_refl _)

def data (q o J S H j : PTm n) : PTm n := pack ![q,o,J,S,H,j]

private def field (j : Fin 6) (x : PTm n) : PTm n := at1 (projections 6 j) x

private theorem subst_field {m : ℕ} (j : Fin 6) (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

private def packed (s x : PTm n) : PTm n :=
  sample s (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x)

def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

ipra_subst data [subst_pack]
ipra_subst packed [subst_field]

/-- Exact readback of the original scheduled Horner derivative. -/
theorem sample_at (s q o J S H j : PTm n) :
    Γ ⊢[PRAAx] ap2 nameF s (data q o J S H j) ≐ sample s q o J S H j := by
  let xs : Fin 6 → PTm n := ![q,o,J,S,H,j]
  let x := pack xs
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have get (i : Fin 6) : Γ ⊢[PRAAx] field i x ≐ xs i := projections_pack xs i
  refine run.eqTrans ?_
  have read : Γ ⊢[PRAAx] packed s x ≐ sample s (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) := by
    unfold packed
    ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [.eqRefl _,get 0,get 1,get 2,get 3,get 4,get 5]
  simpa [xs] using read

/-- The original scheduled derivative stages form a regular Gaussian
name for the fixed original right-edge vertex. -/
theorem name_pointCN (q o J S H j : PTm n) (h : Γ ⊢[PRAAx] source q o J S H j) :
    Γ ⊢[PRAAx] pointCN nameF (data q o J S H j) := by
  let sh (x : PTm n) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (n+2) := var 1
  let t : PTm (n+2) := var 0
  have hs : Δ ⊢[PRAAx] source (sh q) (sh o) (sh J) (sh S) (sh H) (sh j) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift
  have both := distance_from_later_observations
    (sample s (sh q) (sh o) (sh J) (sh S) (sh H) (sh j))
    (sample t (sh q) (sh o) (sh J) (sh S) (sh H) (sh j)) s t
    (sample_later s t _ _ _ _ _ _ hs.wk Prf.hyp0)
    (sample_later t s _ _ _ _ _ _ hs.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,t,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh q) (sh o) (sh J) (sh S) (sh H) (sh j)).eqSymm
      (sample_at t (sh q) (sh o) (sh J) (sh S) (sh H) (sh j)).eqSymm (.eqRefl _) (.eqRefl _) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightTaylorDerivativeName
