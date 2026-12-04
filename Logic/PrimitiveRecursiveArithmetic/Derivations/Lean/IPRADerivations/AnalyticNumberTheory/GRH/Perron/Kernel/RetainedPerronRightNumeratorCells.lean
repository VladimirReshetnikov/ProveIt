import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronNumeratorApproximation

/-! Apply the common numerator polynomial on the literal right-edge cells. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRightNumeratorCells

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFactorBudget (power_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qmul positive_product)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (reciprocal bounded_product bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open RawCharacterIntegralAnchor (inversePower)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronNumeratorPolynomial (numeratorBuffer)
open RetainedPerronNumeratorApproximation (right_numerator_approximation_at_radius)
open RetainedRightContourKernelError (contour_step_bound)
open RetainedRightContourRootSum (contourStep kernelDenominator kernel_denominator_lower rightPoint)
open RetainedRightContourValueTransfer (weightDenominator weight_denominator_positive)
open RetainedRightPerronPhaseWindow (phaseCell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The physical right cell with the common numerator on the same
left-endpoint grid, vertical differential, and smoothing denominator. -/
def rightNumeratorCell (C h S H j : PTm n) : PTm n :=
  qmul (qmul (contourStep S) (reciprocal (kernelDenominator h S H j)))
    (evaluate C (rightPoint S H j))

ipra_subst rightNumeratorCell [RetainedRightContourRootSum.subst_contourStep,
  RetainedRightContourRootSum.subst_kernelDenominator,RetainedRightContourRootSum.subst_rightPoint]

private theorem group_interaction (i d a r u : PTm n) :
    Γ ⊢[PRAAx] qmul i (qmul (qmul d (qmul a r)) u) ≐ qmul (qmul d r) (qmul a (qmul i u)) := by
  let v := qmul i u
  let w := qmul d (qmul a r)
  have first : Γ ⊢[PRAAx] qmul i (qmul w u) ≐ qmul w v :=
    (qmul_associative i w u).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative i w) (.eqRefl u)).eqTrans (qmul_associative w i u))
  have second : Γ ⊢[PRAAx] qmul (qmul a r) v ≐ qmul r (qmul a v) :=
    (qmul_congr (qmul_commutative a r) (.eqRefl v)).eqTrans (qmul_associative r a v)
  exact first.eqTrans ((qmul_associative d (qmul a r) v).eqTrans
    ((qmul_congr (.eqRefl d) second).eqTrans (qmul_associative d r (qmul a v)).eqSymm))

/-- A literal right-edge cell with the exact reciprocal-square real
weight uses the common numerator at the cost of the two phase errors. -/
theorem right_phase_cell_against_numerator_at_radius (p kB kN B N h S H j G V : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hBG : Γ ⊢[PRAAx] le B (unit G))
    (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN)
    (hV : Γ ⊢[PRAAx] le (H+two) V) :
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    Γ ⊢[PRAAx] distanceBounded (qmul (inversePower two N) (phaseCell kB kN B h S H j N))
      (rightNumeratorCell C h S H j) (num 352*pw B (num 3)) (weightDenominator h S*(pw N two*unit p)) := by
  intro C
  let d := contourStep S
  let a := natScale (pw B (num 3)) (ComplexPhase.sample kB B (S*H) j S)
  let r := reciprocal (kernelDenominator h S H j)
  let u := ComplexPhase.sample kN N j (S*H) S
  let i := inversePower two N
  have h6 : Γ ⊢[PRAAx] le one (num 6*h) := positive_product _ _ (Common.one_le_succ (num 5)) hh
  have inverse : Γ ⊢[PRAAx] bounded r one (num 6*h) :=
    inverse_bound _ _ _ h6 (le_refl one) (kernel_denominator_lower h S H j hS)
  have weight : Γ ⊢[PRAAx] bounded (qmul d r) one (weightDenominator h S) :=
    bound_congr (.eqRefl _) (one_mul one) (.eqRefl _)
      (bounded_product _ _ _ _ _ _ hS h6 (contour_step_bound S hS) inverse)
  have error := distance_mul_left (weight_denominator_positive h S hh hS)
    (positive_product _ _ (power_positive N two hN) (unit_positive p)) weight
    (right_numerator_approximation_at_radius p kB kN B N S H j G V hB hN hS hj hBG hNG hpB hpN hV)
  exact distance_congr (group_interaction i d a r u).eqSymm (.eqRefl _) (one_mul _) (.eqRefl _) error

/-- The weighted cell comparison with the original right-mesh height as the radius budget. -/
theorem right_phase_cell_against_numerator (p kB kN B N h S H j G : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hBG : Γ ⊢[PRAAx] le B (unit G))
    (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN) :
    let V := H+two
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    Γ ⊢[PRAAx] distanceBounded (qmul (inversePower two N) (phaseCell kB kN B h S H j N))
      (rightNumeratorCell C h S H j) (num 352*pw B (num 3)) (weightDenominator h S*(pw N two*unit p)) :=
  right_phase_cell_against_numerator_at_radius p kB kN B N h S H j G (H+two)
    hB hN hh hS hj hBG hNG hpB hpN (le_refl (H+two))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRightNumeratorCells
