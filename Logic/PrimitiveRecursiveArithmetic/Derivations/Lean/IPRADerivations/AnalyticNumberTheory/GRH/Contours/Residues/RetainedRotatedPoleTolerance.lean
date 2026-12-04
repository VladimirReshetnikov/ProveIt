import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRotatedPoleRectangle

/-! # Explicit common truncation and refinement costs for weighted poles -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRotatedPoleTolerance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open RetainedHalfPlanePoleDisk (scaleDenominator contractionNumerator scale_positive)
open RetainedRationalPolePrimitive (cellErrorNumerator cellErrorDenominator)
open RetainedRotatedPolePrimitive (cellA cellD cell_den_positive)
open RetainedRotatedPoleRectangle (horizontalGuard verticalGuard weighted_rectangle_error)
open RetainedPoleMeshTranslation (Rotation)
open RetainedInteriorWeightedPole (horizontalF verticalF data)
open RetainedRectangleSubdivision (rectangle)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minDegree (H Q P B V : PTm n) : PTm n :=
  two*P*B*Q*contractionNumerator H Q*V

def minMesh (N P B V : PTm n) : PTm n :=
  two*P*B*(N*(N*N))*V

/-- These integer costs pay both terms of the weighted primitive error,
using any common caps for the perimeter ratio and residue coefficient. -/
theorem cost_paid (H Q P B N S V : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le (minDegree H Q P B V) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N P B V) S) :
    Γ ⊢[PRAAx] le (P*S*(B*cellA H Q N S)*V) (cellD H Q N S) := by
  let C := scaleDenominator H Q
  let T := contractionNumerator H Q
  let a := N*(N*N)*(S*(T+N))
  let b := (Q*T)*((C*S)*(C*S))
  let d := cellD H Q N S
  have hc : Γ ⊢[PRAAx] le one C := scale_positive H Q hQ
  have hs : Γ ⊢[PRAAx] le S (C*S) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right S hc)
  have h₁ : Γ ⊢[PRAAx] le (two*(P*S*(B*a)*V)) d := by
    have pay := mul_le_mul_right (S*S*(T+N)) hM
    have sq := mul_le_mul_right (S*(T+N)) (Common.mul_le_mul hs hs)
    exact le_trans (le_congr (by dsimp [minMesh,a,T]; ipra_ring) (by ipra_ring) pay) sq
  have h₂ : Γ ⊢[PRAAx] le (two*(P*S*(B*b)*V)) d := by
    have pay := mul_le_mul_right (S*((C*S)*(C*S))) (le_trans hN (le_add_right N T))
    exact le_congr (by dsimp [minDegree,b,T]; ipra_ring)
      (by dsimp [d,cellD,cellErrorDenominator,C,T]; ipra_ring) pay
  apply LeanProofs.IPRA.mul_le_cancel (d' := one)
  exact le_congr (by dsimp [a,b,cellA,cellErrorNumerator,C,T]; ipra_ring)
    (by ipra_ring) (add_le_add₂ h₁ h₂)

theorem rectangle_tolerance (o : Rotation) (H Q N J t U r c B D x y W V P T : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D)
    (hT : Γ ⊢[PRAAx] le one T)
    (hP : Γ ⊢[PRAAx] le (two*(W+V)) (P*(t*rawDen r)))
    (hN : Γ ⊢[PRAAx] le (minDegree H Q P B T) N)
    (hM : Γ ⊢[PRAAx] le (minMesh N P B T) (t*rawDen r))
    (hb : Γ ⊢[PRAAx] horizontalGuard o H Q J t U r x y W)
    (hTop : Γ ⊢[PRAAx] horizontalGuard o H Q J t U r x (y+V) W)
    (hr : Γ ⊢[PRAAx] verticalGuard o H Q J t U r (x+W) y V)
    (hl : Γ ⊢[PRAAx] verticalGuard o H Q J t U r x y V) :
    Γ ⊢[PRAAx] distanceBounded (rectangle horizontalF verticalF x y (data J (t*rawDen r) U r c) W V)
      qzero one T := by
  let S := t*rawDen r
  let A := B*cellA H Q N S
  let E := cellD H Q N S
  have hS := positive_product _ _ ht (raw_den_positive r)
  have hE := cell_den_positive H Q N S hQ hS
  have pay := mul_le_mul_right T (mul_le_mul_right A hP)
  have paid := le_trans pay (cost_paid H Q P B N S T hQ hN hM)
  have extra : Γ ⊢[PRAAx] le E (one*(D*E)) :=
    le_congr (one_mul _) (one_mul _).eqSymm (mul_le_mul_right E hD)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hD hE) hT
    (le_trans paid extra) (weighted_rectangle_error o H Q N J t U r c B D x y W V hQ ht hD hc hb hTop hr hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRotatedPoleTolerance
