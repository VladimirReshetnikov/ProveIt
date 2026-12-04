import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightStripSplitMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightCrossingSeparation

/-! Exact right-edge separation for the prescribed principal split. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightCrossingSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianRationalHorner (canonical)
open GaussianRationalL1 (rawDen raw_den_positive)
open PrincipalTaylorSplit (roots leading)
open RetainedInteriorRootSquare (realPositive realNegative)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRightCrossingSeparation (rightVertexRow right_vertex_row_le right_ne_of_root_product_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact rational row of a crossed principal root cannot lie on the
right side of the original rectangle. -/
theorem crossed_root_right_ne (q J L S X U H i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    let k := reportSplitStage q J L
    let R := roots q J k
    let r := entry R i
    (Γ ⊢[PRAAx] lt i (length R)) →
    (Γ ⊢[PRAAx] canonical r) →
    (Γ ⊢[PRAAx] crossingBit J S X U r ≐ one) →
    (Γ ⊢[PRAAx] neg (realPositive J r ≐ two*rawDen r+realNegative r)) := by
  intro k R r live can hit
  let d := rawDen r
  have hd : Γ ⊢[PRAAx] le one d := raw_den_positive r
  have hj := right_vertex_row_le J S X U H r hS hU hit
  have lower := PrincipalRightStripSplitMargin.root_product_lower q J L d H (two*d) (rightVertexRow H r)
    hq hL hd (le_refl _) (le_of_eq_add (d := two*d) (by ipra_ring)) hj hH
  exact right_ne_of_root_product_lower (leading q J k) R J S X U H i hS hU live can hit lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightCrossingSeparation
