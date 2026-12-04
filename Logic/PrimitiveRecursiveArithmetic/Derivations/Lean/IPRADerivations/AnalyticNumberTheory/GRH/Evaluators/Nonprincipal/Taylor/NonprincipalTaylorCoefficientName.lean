import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCoefficientCauchy
import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName

/-!
# The original retained Taylor coefficient as a Gaussian name

Every observation is the original scheduled finite fold for the selected
retained packet, anchor and degree. The same fixed addition to the
requested precision applies to every packet and degree.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientName

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono distance_from_later_observations)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (scheduledExponentCoefficient)
open NonprincipalTaylorCoefficientCauchy (cauchyBudget scheduled_coefficient_cauchy)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The packet index lies in the generated retained block of the positive modulus. -/
def source (q b : PTm k) : Fm PTm k :=
  (q ≐ succ (pred q)) ⋏ lt b (count q)

/-- The literal unfactored finite coefficient at an original schedule stage. -/
def scheduled (q b J s j : PTm k) : PTm k :=
  let T := entry (block q) b
  scheduledExponentCoefficient (sndT T) q (fstT T) J s j

/-- The fixed shift pays the phase floor (526) and dyadic budget (16). -/
def clock (s : PTm k) : PTm k := s+num 542

/-- The finite name observation, evaluated by the original scheduled computation. -/
def sample (s q b J j : PTm k) : PTm k := scheduled q b J (clock s) j

ipra_subst source [GeneratedExponentTables.subst_count,subst_lt]
ipra_subst scheduled
ipra_subst clock
ipra_subst sample

private theorem clock_floor (s : PTm k) : Γ ⊢[PRAAx] le (phasePrecisionFloor (s+num 16)) (clock s) :=
  le_congr (by unfold phasePrecisionFloor clock; ipra_ring) (.eqRefl _) (le_refl (clock s))

private theorem budget_le : Γ ⊢[PRAAx] le (cauchyBudget : PTm k) (unit (num 16)) := by
  refine le_of_eq_add (d := num 6483) ?_
  have h2 : Γ ⊢[PRAAx] pw two (num 16) ≐ num 65536 := pw_numeral 2 16
  have h3 : Γ ⊢[PRAAx] pw (num 3) (num 8) ≐ num 6561 := pw_numeral 3 8
  unfold cauchyBudget productBudget unit
  apply deriveNat
  simp only [LeanProofs.IPRA.Q.mk_add,LeanProofs.IPRA.Q.mk_mul,map_add,map_mul]
  rw [natEq h2,natEq h3]
  ipra_simps
  ring

/-- Any original observation at or beyond the requested stage is within
the requested dyadic radius of the fast name sample. -/
theorem later_observation (s u q b J j : PTm k) (h : Γ ⊢[PRAAx] source q b)
    (hu : Γ ⊢[PRAAx] le (clock s) u) :
    Γ ⊢[PRAAx] distanceBounded (scheduled q b J u j) (sample s q b J j) one (unit s) := by
  have raw := scheduled_coefficient_cauchy q b J (clock s) u j (s+num 16)
    h.andE₁ h.andE₂ (clock_floor s) hu
  have scale : Γ ⊢[PRAAx] unit (s+num 16) ≐ unit s*unit (num 16) := pw_add two s (num 16)
  have pay : Γ ⊢[PRAAx] le (cauchyBudget*unit s) (one*unit (s+num 16)) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (scale.eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right (unit s) budget_le)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (s+num 16)) (unit_positive s) pay raw

theorem later_sample (s u q b J j : PTm k) (h : Γ ⊢[PRAAx] source q b)
    (hu : Γ ⊢[PRAAx] le s u) :
    Γ ⊢[PRAAx] distanceBounded (sample u q b J j) (sample s q b J j) one (unit s) :=
  later_observation s (clock u) q b J j h (add_le_add_right (num 542) hu)

theorem sample_canonical (s q b J j : PTm k) : Γ ⊢[PRAAx] canonical (sample s q b J j) :=
  NonprincipalTaylorCoefficientProgram.scheduled_coefficient_canonical _ _ _ _ _

/-- The common modulus, retained index, anchor index and coefficient degree. -/
def data (q b J j : PTm k) : PTm k := pairT (pairT q b) (pairT J j)

private def packed (s x : PTm k) : PTm k :=
  sample s (fstT (fstT x)) (sndT (fstT x)) (fstT (sndT x)) (sndT (sndT x))

def nameF : PR 2 := PTm.toPR (packed (var 0) (var 1))

ipra_subst data
ipra_subst packed

/-- The compiled name reads back to the actual shifted scheduled coefficient. -/
theorem sample_at (s q b J j : PTm k) : Γ ⊢[PRAAx]
    ap2 nameF s (data q b J j) ≐ sample s q b J j := by
  let x := data q b J j
  have run : Γ ⊢[PRAAx] ap2 nameF s x ≐ packed s x := by
    simpa only [nameF,ap2,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (packed (var 0) (var 1) : PTm 2) ![s,x]
  have left : Γ ⊢[PRAAx] fstT x ≐ pairT q b := fst_pair _ _
  have right : Γ ⊢[PRAAx] sndT x ≐ pairT J j := snd_pair _ _
  refine run.eqTrans ?_
  unfold packed
  ipra_congr (sample (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl _,(congrFst left).eqTrans (fst_pair _ _),(congrSnd left).eqTrans (snd_pair _ _),
      (congrFst right).eqTrans (fst_pair _ _),(congrSnd right).eqTrans (snd_pair _ _)]

/-- The observations satisfy the existing fast Cauchy point formula in iPRA. -/
theorem name_pointCN (q b J j : PTm k) (h : Γ ⊢[PRAAx] source q b) :
    Γ ⊢[PRAAx] pointCN nameF (data q b J j) := by
  let sh (x : PTm k) := Syn.shift (Syn.shift x)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let s : PTm (k+2) := var 1
  let v : PTm (k+2) := var 0
  have hs : Δ ⊢[PRAAx] source (sh q) (sh b) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using h.shift.shift
  have both := distance_from_later_observations
    (sample s (sh q) (sh b) (sh J) (sh j)) (sample v (sh q) (sh b) (sh J) (sh j)) s v
    (later_sample s v _ _ _ _ hs.wk Prf.hyp0) (later_sample v s _ _ _ _ hs.wk Prf.hyp0)
  refine .allI (.allI ?_)
  simpa only [pointCN,s,v,sh,Syn.shift,subst_data,Δ,GaussianEuclideanPointDistance.unit,
    GaussianCoefficientNameBounds.unit] using
    distance_congr (sample_at s (sh q) (sh b) (sh J) (sh j)).eqSymm
      (sample_at v (sh q) (sh b) (sh J) (sh j)).eqSymm (.eqRefl _) (.eqRefl _) both

theorem name_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (source (var 0) (var 1) ⟶ pointCN nameF (data (var 0) (var 1) (var 2) (var 3))) :=
  closeUniv 4 (.impI (name_pointCN _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorCoefficientName
