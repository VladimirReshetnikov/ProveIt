import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleAntiderivative

/-! # Local finite error to an absolute rectangle bound from a primitive -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectanglePrimitiveError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qzero)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalParameterTelescope (forward)
open GaussianRationalFiniteSum (sum)
open GaussianNamedDifference (difference_distance)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedRectangleAntiderivative (horizontalBody horizontalData verticalBody verticalData
  signed rectangle_telescope)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Local finite increment comparisons on the actual rows suffice for
an absolute signed bound. The common primitive cancels at the exact
rectangle corners. All four counts remain explicit in the error. -/
theorem rectangle_error (F : PR 2) (fb ft fr fl : PTm 2)
    (p J S L U xb xt xr xl Eb Et Er El D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hb : Γ ⊢[PRAAx] termsDistance fb (forward (horizontalBody F)) (rowCount S L) xb
      (horizontalData p J L S zero U) Eb D)
    (ht : Γ ⊢[PRAAx] termsDistance ft (forward (horizontalBody F)) (rowCount S L) xt
      (horizontalData p J L S U zero) Et D)
    (hr : Γ ⊢[PRAAx] termsDistance fr (forward (verticalBody F)) (two*U) xr
      (verticalData p J (two*S) S U) Er D)
    (hl : Γ ⊢[PRAAx] termsDistance fl (forward (verticalBody F)) (two*U) xl
      (verticalData p J L S U) El D) :
    Γ ⊢[PRAAx] distanceBounded (signed
      (sum fb (rowCount S L) xb) (sum ft (rowCount S L) xt)
      (sum fr (two*U) xr) (sum fl (two*U) xl)) qzero
      (rowCount S L*(Eb+Et)+two*U*(Er+El)) D := by
  have b := sum_distance _ _ (rowCount S L) _ _ _ _ hD hb
  have t := sum_distance _ _ (rowCount S L) _ _ _ _ hD ht
  have r := sum_distance _ _ (two*U) _ _ _ _ hD hr
  have l := sum_distance _ _ (two*U) _ _ _ _ hD hl
  have horizontal := difference_distance _ _ _ _ _ _ _ hD b t
  have three := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD horizontal r
  have all := difference_distance _ _ _ _ _ _ _ hD three l
  exact distance_congr (.eqRefl _) (rectangle_telescope F p J S L U hS hL)
    (by ipra_ring) (.eqRefl _) all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRectanglePrimitiveError
