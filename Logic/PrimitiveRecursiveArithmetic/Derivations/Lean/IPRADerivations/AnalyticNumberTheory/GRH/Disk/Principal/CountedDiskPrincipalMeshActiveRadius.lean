import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorActiveRadius

/-! The signed mesh eligibility test fits within the active Taylor
comparison radius of the original report. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshActiveRadius

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalMeshBudget (eligible_query)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianReconstructionRoots (norm_from_distance)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem eligible_active_radius (q J L S H i j u : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hl : Γ ⊢[PRAAx] le S (two*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(H*S))) (hu : Γ ⊢[PRAAx] bounded u one one) :
    let M := mesh q J (succ (reportSplitStage q J L)) (clearanceDenominator q J L)
    let B := unit (separationPrecision L)
    (Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M)) →
    (Γ ⊢[PRAAx] bounded (chartPoint (vertexCenter J S H j) u) (monus (num 4*anchor J) one) (num 4)) := by
  intro M B hn
  let A := anchor J
  let z := chartPoint (vertexCenter J S H j) u
  let z₀ := centeredVertex J S H i j
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have dpos : Γ ⊢[PRAAx] le one (num 1024*L) :=
    positive_product _ _ (Common.one_le_succ (num 1023)) hL
  have dist : Γ ⊢[PRAAx] distanceBounded z₀ z (num 31) (num 1024*L) :=
    (eligible_query q J L S H i j u hq hL hS hH hj hu hn).andE₂
  have small : Γ ⊢[PRAAx] le (num 31*num 8) (one*(num 1024*L)) := by
    ipra_le 1024*sl hL+776
  have paid := distance_symmetric _ _ _ _ h8 (distance_radius_mono _ _ _ _ _ _ dpos h8 small dist)
  have inside := norm_from_distance z z₀ one (num 8) (monus (num 8*A) (num 3)) (num 8) h8 h8 paid
    (centered_vertex_three_eighths_gap J S H i j hS hl hr hj hH)
  have hA := anchor_positive (Γ := Γ) J
  have A4 : Γ ⊢[PRAAx] le one (num 4*A) := positive_product _ _ h4 hA
  have A8 : Γ ⊢[PRAAx] le (num 3) (num 8*A) :=
    le_trans (le_of_eq_add (d := num 5) (by ipra_ring))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 8) hA))
  have e₄ := natEq (eq_add_of_le A4)
  have e₈ := natEq (eq_add_of_le A8)
  have eq : Γ ⊢[PRAAx] ((one*num 8+monus (num 8*A) (num 3)*num 8)*num 4) ≐
      (monus (num 4*A) one*(num 8*num 8)) := by
    apply deriveNat
    ipra_simps
    linear_combination -32*e₈ + 64*e₄
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ h8 h8) h4
    (le_congr eq.eqSymm (.eqRefl _) (le_refl _)) inside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshActiveRadius
