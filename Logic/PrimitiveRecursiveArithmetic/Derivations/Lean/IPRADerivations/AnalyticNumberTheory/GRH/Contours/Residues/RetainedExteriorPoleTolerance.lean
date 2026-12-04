import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorPoleRectangle

/-! # Explicit depth and mesh costs for the exterior bare pole -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPoleTolerance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedExteriorPoleDisk (scaleDenominator contractionNumerator scale_lower)
open RetainedExteriorPolePrimitiveStep (cellErrorNumerator cellErrorDenominator)
open RetainedExteriorPoleRectangle (poleFold pole_fold_bound cell_error_denominator_positive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def perimeterBound (H : PTm n) : PTm n := num 4*(H+one)

def minDegree (H V : PTm n) : PTm n :=
  num 8*perimeterBound H*contractionNumerator H*V

def minMesh (H N V : PTm n) : PTm n :=
  two*perimeterBound H*(N*(N*N))*V

private theorem count_bound (H S L U : PTm n) (hU : Γ ⊢[PRAAx] le U (H*S)) :
    Γ ⊢[PRAAx] le (two*(rowCount S L+two*U)) (perimeterBound H*S) := by
  have hc : Γ ⊢[PRAAx] le (rowCount S L) (two*S) := Common.monus_le_self (two*S) L
  have ht := add_le_add₂ hc (mul_le_mul_left two hU)
  exact le_congr (.eqRefl _) (by unfold perimeterBound; ipra_ring) (mul_le_mul_left two ht)

private theorem cost_paid (H N S V : PTm n)
    (hN : Γ ⊢[PRAAx] le (minDegree H V) N)
    (hM : Γ ⊢[PRAAx] le (minMesh H N V) S) :
    Γ ⊢[PRAAx] le (perimeterBound H*S*cellErrorNumerator H N S*V) (cellErrorDenominator H N S) := by
  let C := scaleDenominator H
  let B := contractionNumerator H
  let K := perimeterBound H
  let A := N*(N*N)*(S*(B+N))
  let T := num 4*B*((C*S)*(C*S))
  let D := cellErrorDenominator H N S
  have hC : Γ ⊢[PRAAx] le one C := le_trans Common.one_le_two (scale_lower H)
  have hs : Γ ⊢[PRAAx] le S (C*S) := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right S hC)
  have h1 : Γ ⊢[PRAAx] le (two*(K*S*A*V)) D := by
    have pay := mul_le_mul_right (S*S*(B+N)) hM
    have sq := mul_le_mul_right (S*(B+N)) (Common.mul_le_mul hs hs)
    exact le_trans (le_congr (by unfold minMesh K A; ipra_ring) (by ipra_ring) pay) sq
  have h2 : Γ ⊢[PRAAx] le (two*(K*S*T*V)) D := by
    have pay := mul_le_mul_right (S*((C*S)*(C*S))) (le_trans hN (le_add_right N B))
    exact le_congr (by unfold minDegree T K B; ipra_ring) (by unfold D cellErrorDenominator; ipra_ring) pay
  apply LeanProofs.IPRA.mul_le_cancel (d' := one)
  exact le_congr (by unfold A T cellErrorNumerator; ipra_ring) (by ipra_ring) (add_le_add₂ h1 h2)

/-- A sufficient explicit choice of primitive depth and physical mesh
makes the absolute signed exterior-pole fold at most 1/V. -/
theorem pole_fold_tolerance (H N S L U V : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hl : Γ ⊢[PRAAx] le S (num 4*L)) (hU : Γ ⊢[PRAAx] le U (H*S))
    (hV : Γ ⊢[PRAAx] le one V)
    (hN : Γ ⊢[PRAAx] le (minDegree H V) N) (hM : Γ ⊢[PRAAx] le (minMesh H N V) S) :
    Γ ⊢[PRAAx] distanceBounded (poleFold S L U) qzero one V := by
  have pay := mul_le_mul_right V (mul_le_mul_right (cellErrorNumerator H N S) (count_bound H S L U hU))
  exact distance_radius_mono _ _ _ _ _ _ (cell_error_denominator_positive H N S hS) hV
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans pay (cost_paid H N S V hN hM)))
    (pole_fold_bound H N S L U hS hL hl hU)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorPoleTolerance
