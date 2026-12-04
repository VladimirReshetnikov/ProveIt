import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedPolynomialPrimitive

/-! # Quadratic mesh error for the finite polynomial primitive -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPolynomialPrimitiveCell

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul evaluate canonical)
open GaussianRationalSyntheticDivision (canonicalCoefficients qsub_congr qmul_congr)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalReconstruction (evaluate_congr)
open GaussianRationalUniformFirstOrderPolynomial (constant first_order_bound)
open GaussianRationalFirstOrderPolynomial (remainder slope)
open RetainedPolynomialPrimitive (primitive primitive_length derivative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorConstant (C N V : PTm n) : PTm n :=
  constant (primitive C N) (succ N) V

/-- The same finite primitive works on every horizontal or vertical
mesh cell. Its quadratic local error yields a first-order rectangle
error after summing the original oriented rows. -/
theorem cell_error (C N z w V S A B : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hV : Γ ⊢[PRAAx] le one V) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hlo : Γ ⊢[PRAAx] lower z A B) (hw : Γ ⊢[PRAAx] canonical w)
    (hz : Γ ⊢[PRAAx] bounded z V one) (hwV : Γ ⊢[PRAAx] bounded w V one)
    (step : Γ ⊢[PRAAx] distanceBounded w z one S) :
    let P := primitive C N
    let Δ := qsub w z
    Γ ⊢[PRAAx] distanceBounded (qsub (evaluate P w) (evaluate P z)) (qmul Δ (evaluate C z))
      (errorConstant C N V) (S*S) := by
  let P := primitive C N
  let Δ := qsub w z
  have endpoint := add_sub_right z w hw
  have w' := bound_congr endpoint.eqSymm (.eqRefl _) (.eqRefl _) hwV
  have d := first_order_bound P z Δ (succ N) V one S (primitive_length C N) hV hz w' hS step
  have de : Γ ⊢[PRAAx] remainder P z Δ (succ N) ≐
      qsub (qsub (evaluate P w) (evaluate P z)) (qmul Δ (evaluate C z)) :=
    qsub_congr (qsub_congr (evaluate_congr (.eqRefl _) endpoint) (.eqRefl _))
      (qmul_congr (.eqRefl _) (derivative C N z A B hC hc hA hB hlo))
  exact bound_congr de (by unfold errorConstant; ipra_ring) (.eqRefl _) d

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPolynomialPrimitiveCell
