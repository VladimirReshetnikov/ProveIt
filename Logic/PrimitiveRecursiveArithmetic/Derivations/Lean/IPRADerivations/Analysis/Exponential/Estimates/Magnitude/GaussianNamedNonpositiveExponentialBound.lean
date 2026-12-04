import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianSignedNameExponentialOrder
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianSquaredNormUpper
import IPRADerivations.Analysis.Euler.VerticalBounds.Integrands.GaussianEulerVerticalNormTransfer

/-! Bound a complex exponential name from one late nonpositive real-coordinate observation. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.Analysis.GaussianNamedNonpositiveExponentialBound

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianExponentialRealPart (squarePrecision)
open GaussianExponentialRealPartMajorant (expF expData majorant original_actual_squared_norm_upper)
open GaussianExponentialRadiusIndependence (same_input_precision)
open GaussianEulerVerticalNormTransfer (square_clock_later)
open GaussianFastValueCut (exponent query_budget)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameEquivalence (point_at_later)
open GaussianNamedInverseRate (diagonal_rate)
open GaussianNamedPositiveExponentialOrder (sampleOrder order_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric norm_from_distance_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance squared_tolerance_represents)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianSignedNameExponentialOrder (constant_input exponential_own_sample_rate)
open GaussianSquaredNormUpper (bound_of_dyadic_squared_upper)
open RationalArgmin (rationalLE)
open RationalValueBounds (upper upper_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem constant_reference_bound (q p : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (fstT q) (natCode zero)) :
    Γ ⊢[PRAAx] bounded (ap2 expF p (expData q)) (unit p+num 3) (unit p) := by
  let s := p+p
  let k := squarePrecision expF s (expData q)
  let v := ap2 expF k (expData q)
  let U := unit p
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have base : Γ ⊢[PRAAx] majorant zero ≐ one :=
    (congrAp2 powF (mul_zero two) (.eqRefl (num 3))).eqTrans (pw_zero (num 3))
  have scale : Γ ⊢[PRAAx] squaredTolerance (one : PTm n) one ≐ natCode one := by
    ipra_congr (RationalIntegerNormalization.normalize (ZT.ofNat (var 0)) (var 1) : PTm 2)
      with [one_mul one,one_mul one] using [squaredTolerance,natCode]
  have square : Γ ⊢[PRAAx] upper (qnormSq v) (squaredTolerance one one) one (unit s) :=
    upper_congr (.eqRefl _) ((natCode_congr base).eqTrans scale.eqSymm) (.eqRefl _) (.eqRefl _)
      (original_actual_squared_norm_upper q zero s h)
  have atLate : Γ ⊢[PRAAx] bounded v (U+one) U :=
    bound_congr (.eqRefl _) (by ipra_ring) (one_mul U)
      (bound_of_dyadic_squared_upper v (squaredTolerance one one) one one p (le_refl one)
        (squared_tolerance_represents one one (le_refl one)) square)
  have reg := GaussianRadiusExponentialName.name_regular constantF _ q (exponential_input constantF q (constant_regular (Γ := Γ) q))
  have hk : Γ ⊢[PRAAx] le p k := le_trans (le_add_right p p) (square_clock_later expF s (expData q))
  have near := distance_symmetric _ _ _ _ hU (point_at_later expF (expData q) p k reg hk)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (norm_from_distance_same hU near atLate)

/-- At any certified exponential radius, the sample at a constant
argument with nonpositive real coordinate has a uniform norm bound. -/
theorem constant_bound (q R p : PTm n)
    (hq : Γ ⊢[PRAAx] bounded q R one)
    (h : Γ ⊢[PRAAx] rationalLE (fstT q) (natCode zero)) :
    Γ ⊢[PRAAx] bounded (ap2 expF p (GaussianRadiusExponentialName.data R q)) (unit p+num 5) (unit p) := by
  have close := same_input_precision constantF R (GaussianNameBounds.U constantF q) q p
    (constant_input q R hq) (exponential_input constantF q (constant_regular q))
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same (unit_positive p) close (constant_reference_bound q p h))

/-- A single original exponential observation is bounded using the exact
sign of its sampled real input at the displayed later clock. This
conclusion imposes no restriction on the imaginary coordinate. -/
theorem named_bound_at (f : PR 2) (R x p : PTm n)
    (hf : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input f R x)
    (h : let j := exponent (factor R) p
      Γ ⊢[PRAAx] rationalLE (fstT (ap2 f j x)) (natCode zero)) :
    Γ ⊢[PRAAx] bounded (ap2 (GaussianRadiusExponentialName.nameF f) p (GaussianRadiusExponentialName.data R x))
      (unit p+num 8) (unit p) := by
  let j := exponent (factor R) p
  let U := unit p
  let V := unit j
  let q := ap2 f j x
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hV : Γ ⊢[PRAAx] le one V := unit_positive j
  have pay : Γ ⊢[PRAAx] le (factor R*U) V := query_budget _ _
  have qBound := GaussianRadiusExponentialName.bounded_samples_at f R x j hf.andE₂
  have raw := diagonal_rate _ _ _ _ _ _ p hV (exponential_own_sample_rate f R x j hf)
  have near : Γ ⊢[PRAAx] distanceBounded
      (ap2 (GaussianRadiusExponentialName.nameF f) p (GaussianRadiusExponentialName.data R x))
      (ap2 expF p (GaussianRadiusExponentialName.data R q)) (num 3) U := by
    apply distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hV hU) hU _ raw
    change Γ ⊢[PRAAx] le ((factor R*one*U+two*V)*U) (num 3*(V*U))
    ipra_le (Groth.ι (Q.mk Γ U))*sl pay
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same hU near (constant_bound q R p qBound h))

end LeanProofs.IPRA.Analysis.GaussianNamedNonpositiveExponentialBound
