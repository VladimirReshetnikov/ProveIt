import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianSignedNameExponentialOrder
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderEnvelope
import IPRADerivations.Analysis.Names.Arithmetic.RationalGaussianNameEmbedding

/-!
# Monotonicity of the actual named exponential for real order

At each observation the input queries either have the required order or
are reversed by at most two dyadic units. In the ordered case use the
exact signed constant comparison at the same Taylor cutoff. In the
reversed case use the uniform finite Taylor difference bound. The
one-sided envelope at the original observation clocks gives real order.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianNamedExponentialRealOrder

open_ipra
open GaussianRadiusExponentialName (input nameF data sample sample_at query index inputPrecision query_bound)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at constant_real_order)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at scalar_coordinate_distance)
open GaussianNamedRealOrderEnvelope (envelope order_from_envelope)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (canonical)
open RationalGaussianEmbedding (axis canonical_axis_roundtrip)
open RationalValueBounds (upper upper_of_radius upper_congr upper_two_errors_same upper_of_order upper_mono)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianRationalPolynomialExponential (scalarSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allowance (R : PTm n) : PTm n := two+GaussianRadiusExponentialLipschitzRate.factor R*two

private theorem constant_taylor (R p q : PTm n) :
    Γ ⊢[PRAAx] sample constantF R p q ≐ scalarSum q (index R p) :=
  (sample_at constantF R p q).eqTrans
    (GaussianNameConjugation.scalar_sum_congr _ (constant_at (inputPrecision R p) q))

private theorem upper_of_close_queries (u v R p : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u ⋏ axis u) (hv : Γ ⊢[PRAAx] canonical v ⋏ axis v)
    (bu : Γ ⊢[PRAAx] bounded u R one) (bv : Γ ⊢[PRAAx] bounded v R one)
    (h : Γ ⊢[PRAAx] upper (fstT u) (fstT v) two (unit (inputPrecision R p)))
    (reverse : Γ ⊢[PRAAx] RationalArgmin.rationalLE (fstT v) (fstT u)) :
    Γ ⊢[PRAAx] upper (fstT (scalarSum u (index R p))) (fstT (scalarSum v (index R p)))
      (allowance R) (unit p) := by
  let t := inputPrecision R p
  have ht := unit_positive (Γ := Γ) t
  have hu' := canonical_axis_roundtrip _ hu.andE₁ hu.andE₂
  have hv' := canonical_axis_roundtrip _ hv.andE₁ hv.andE₂
  have radius := RationalValueBounds.radius_of_upper _ _ _ _ h (upper_of_order _ _ _ _ reverse)
  have dist := GaussianRationalDistanceOrder.distance_congr hu' hv' (.eqRefl _) (.eqRefl _)
    (RationalGaussianNameEmbedding.distance_from_radius _ _ _ _ ht radius)
  have sums := GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz u v R two (unit t) (index R p) ht bu bv dist
  have later := GaussianExponentialReference.unit_monotone (GaussianRadiusExponentialLipschitzRate.original_clock_later (Γ := Γ) R p)
  have coarse := GaussianRationalDistanceOrder.distance_radius_mono_den (unit_positive p) later sums
  apply upper_mono _ _ _ _ _ _ (unit_positive p)
    (upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ (unit_positive p) coarse))
  exact le_of_eq_add (d := two*unit p) (by unfold allowance GaussianRadiusExponentialLipschitzRate.factor; ipra_ring)

private theorem upper_of_ordered_queries (u v R p : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u ⋏ axis u) (hv : Γ ⊢[PRAAx] canonical v ⋏ axis v)
    (bu : Γ ⊢[PRAAx] bounded u R one) (bv : Γ ⊢[PRAAx] bounded v R one)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalLE (fstT u) (fstT v)) :
    Γ ⊢[PRAAx] upper (fstT (scalarSum u (index R p))) (fstT (scalarSum v (index R p)))
      (allowance R) (unit p) := by
  have cmp := upper_two_errors_same (unit_positive p)
    (real_order_at _ _ _ _ p p (constant_real_order u v R hu hv bu bv h))
  have exactCmp := upper_congr (congrFst (constant_taylor R p u)) (congrFst (constant_taylor R p v))
    (.eqRefl _) (.eqRefl _) cmp
  apply upper_mono _ _ _ _ _ _ (unit_positive p) exactCmp
  exact le_of_eq_add (d := pw (num 3) R*two*unit p) (by unfold allowance GaussianRadiusExponentialLipschitzRate.factor; ipra_ring)

private theorem comparison_at (f g : PR 2) (R x y p : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (hg : Γ ⊢[PRAAx] input g R y)
    (fr : Γ ⊢[PRAAx] realSamples f x) (gr : Γ ⊢[PRAAx] realSamples g y)
    (ord : Γ ⊢[PRAAx] realOrder f g x y) :
    Γ ⊢[PRAAx] upper (fstT (sample f R p x)) (fstT (sample g R p y)) (allowance R) (unit p) := by
  let t := inputPrecision R p
  let u := query f R p x
  let v := query g R p y
  have hu := real_sample_at f x t fr
  have hv := real_sample_at g y t gr
  have bu := query_bound f R x p hf
  have bv := query_bound g R y p hg
  have cmp := upper_two_errors_same (unit_positive t) (real_order_at f g x y t t ord)
  apply upper_congr (congrFst (sample_at f R p x)).eqSymm (congrFst (sample_at g R p y)).eqSymm (.eqRefl _) (.eqRefl _)
  refine .orE (RationalArgmin.total (fstT u) (fstT v)) ?_ ?_
  · exact upper_of_ordered_queries u v R p hu.wk hv.wk bu.wk bv.wk Prf.hyp0
  · exact upper_of_close_queries u v R p hu.wk hv.wk bu.wk bv.wk cmp.wk Prf.hyp0

private theorem common_radius (f g : PR 2) (R x y : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (hg : Γ ⊢[PRAAx] input g R y)
    (fr : Γ ⊢[PRAAx] realSamples f x) (gr : Γ ⊢[PRAAx] realSamples g y)
    (ord : Γ ⊢[PRAAx] realOrder f g x y) :
    Γ ⊢[PRAAx] realOrder (nameF f) (nameF g) (data R x) (data R y) := by
  apply order_from_envelope _ _ _ _ (allowance R)
    (GaussianRadiusExponentialName.name_regular _ _ _ hf) (GaussianRadiusExponentialName.name_regular _ _ _ hg)
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let sh (z : PTm n) := Syn.shift z
  have fs : Δ ⊢[PRAAx] input f (sh R) (sh x) := by simpa [Δ, sh, Fm.shift, Syn.shift] using hf.shift
  have gs : Δ ⊢[PRAAx] input g (sh R) (sh y) := by simpa [Δ, sh, Fm.shift, Syn.shift] using hg.shift
  have rs : Δ ⊢[PRAAx] realSamples f (sh x) := by simpa [Δ, sh, Fm.shift, Syn.shift] using fr.shift
  have ts : Δ ⊢[PRAAx] realSamples g (sh y) := by simpa [Δ, sh, Fm.shift, Syn.shift] using gr.shift
  have os : Δ ⊢[PRAAx] realOrder f g (sh x) (sh y) := by simpa [Δ, sh, Fm.shift, Syn.shift] using ord.shift
  simpa only [envelope, Δ, sh, Syn.shift, GaussianRadiusExponentialName.subst_data, allowance, PTm.subst_add,
    PTm.subst_mul, GaussianRadiusExponentialLipschitzRate.subst_factor, num, two, one, PTm.subst_succ, PTm.subst_zero, sample] using
    comparison_at f g (sh R) (sh x) (sh y) (var 0) fs gs rs ts os

/-- The actual radius exponential preserves non-strict order of real names, with independent radii. -/
theorem exponential_order (f g : PR 2) (R S x y : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (hg : Γ ⊢[PRAAx] input g S y)
    (fr : Γ ⊢[PRAAx] realSamples f x) (gr : Γ ⊢[PRAAx] realSamples g y)
    (ord : Γ ⊢[PRAAx] realOrder f g x y) :
    Γ ⊢[PRAAx] realOrder (nameF f) (nameF g) (data R x) (data S y) := by
  let U := R+S
  have fw : Γ ⊢[PRAAx] input f U x := GaussianExponentialRadiusIndependence.input_widen f R U x hf (le_add_right _ _)
  have gw : Γ ⊢[PRAAx] input g U y := GaussianExponentialRadiusIndependence.input_widen g S U y hg (le_add_left _ _)
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (GaussianExponentialRadiusIndependence.same_input_cross f R U x hf fw)
    (GaussianExponentialRadiusIndependence.same_input_cross g U S y gw hg)
    (common_radius f g U x y fw gw fr gr ord)

end LeanProofs.IPRA.Analysis.GaussianNamedExponentialRealOrder
