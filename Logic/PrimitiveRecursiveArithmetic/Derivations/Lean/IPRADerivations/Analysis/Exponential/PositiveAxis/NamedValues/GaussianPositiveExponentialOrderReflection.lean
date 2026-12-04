import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedExponentialRealOrder
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialSeparation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalUpperAddition
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfNinthProductLower

/-!
# Reflect order through the nonnegative real exponential

For nonnegative real inputs the actual Taylor sum has lower slope one
at any cutoff retaining the linear term. Apply that estimate at the
original named exponential queries and use regularity to return to the
requested input observations.
-/

namespace LeanProofs.IPRA.Analysis.GaussianPositiveExponentialOrderReflection

open_ipra
open GaussianRationalHorner (canonical)
open GaussianPositiveRealArithmetic (positive subst_positive)
open GaussianRationalPolynomialExponential (scalarSum subst_scalarSum scalar_sum_succ)
open GaussianScalarExponentialDiagonal (coefficient)
open GaussianPositiveExponentialOrder (coefficient_monotone)
open GaussianExponentialLinearRemainder (scalar_linear_prefix)
open GaussianPositiveExponentialSeparation (original_cutoff_positive)
open RationalGaussianRealPart (real_add)
open RationalArithmetic (add negative subst_add add_guard)
open RationalAlgebra (add_congr add_associative add_commutative)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive total)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalHalfNinthProductLower (add_negative_cancel)
open RationalUpperAddition (add_upper_order_right)
open RationalValueBounds (upper upper_of_order upper_of_radius upper_congr upper_order_left
  upper_two_errors_same upper_triangle_same)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at)
open GaussianNamedPositiveExponentialOrder (positiveSamples positive_at realOrder real_order_at scalar_coordinate_distance)
open GaussianRadiusExponentialName (input nameF data sample_at inputPrecision index)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedRealOrderEnvelope (order_from_envelope)
open GaussianNameEquivalence (point_at)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def gapLaw (u v k : PTm n) : Fm PTm n :=
  rationalLE (add (fstT u) (fstT (scalarSum v (succ k)))) (add (fstT v) (fstT (scalarSum u (succ k))))

ipra_subst gapLaw [subst_rationalLE, subst_add, subst_fstT, subst_scalarSum, PTm.subst_succ]

private theorem gap_zero (u v : PTm n) (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v) :
    Γ ⊢[PRAAx] gapLaw u v zero := by
  have first := (congrFst (scalar_linear_prefix (Γ := Γ) v hv)).eqTrans (real_add _ _)
  have last := (congrFst (scalar_linear_prefix (Γ := Γ) u hu)).eqTrans (real_add _ _)
  have permutation (a b c : PTm n) : Γ ⊢[PRAAx] add a (add b c) ≐ add c (add b a) :=
    (add_associative a b c).eqSymm.eqTrans ((add_commutative (add a b) c).eqTrans (add_congr (.eqRefl _) (add_commutative a b)))
  exact rationalLE_congr (add_congr (.eqRefl _) first).eqSymm
    ((permutation _ _ _).eqTrans (add_congr (.eqRefl _) last).eqSymm) (reflexive _)

private theorem gap_step (u v k : PTm n) (hu : Γ ⊢[PRAAx] positive u) (hv : Γ ⊢[PRAAx] positive v)
    (h : Γ ⊢[PRAAx] rationalLE (fstT v) (fstT u)) (ih : Γ ⊢[PRAAx] gapLaw u v k) :
    Γ ⊢[PRAAx] gapLaw u v (succ k) := by
  have a := (congrFst (scalar_sum_succ (Γ := Γ) v (succ k))).eqTrans (real_add _ _)
  have b := (congrFst (scalar_sum_succ (Γ := Γ) u (succ k))).eqTrans (real_add _ _)
  have first := (add_congr (.eqRefl (fstT u)) a).eqTrans (add_associative _ _ _).eqSymm
  have last := (add_congr (.eqRefl (fstT v)) b).eqTrans (add_associative _ _ _).eqSymm
  exact rationalLE_congr first.eqSymm last.eqSymm
    (add_monotone _ _ _ _ ih (coefficient_monotone v u (succ (succ k)) hv hu h))

private theorem gap (u v k : PTm n) (hu : Γ ⊢[PRAAx] canonical u ⋏ positive u)
    (hv : Γ ⊢[PRAAx] canonical v ⋏ positive v) (h : Γ ⊢[PRAAx] rationalLE (fstT v) (fstT u)) :
    Γ ⊢[PRAAx] gapLaw u v k := by
  have hp : Γ.map Fm.shift ⊢[PRAAx] positive (Syn.shift u) := by simpa [Fm.shift, Syn.shift] using hu.andE₂.shift
  have vp : Γ.map Fm.shift ⊢[PRAAx] positive (Syn.shift v) := by simpa [Fm.shift, Syn.shift] using hv.andE₂.shift
  have hs : Γ.map Fm.shift ⊢[PRAAx] rationalLE (fstT (Syn.shift v)) (fstT (Syn.shift u)) := by
    simpa [Fm.shift, Syn.shift] using h.shift
  have all : Γ ⊢[PRAAx] .all (gapLaw (Syn.shift u) (Syn.shift v) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_gapLaw]
    · exact gap_zero u v hu.andE₁ hv.andE₁
    · exact gap_step _ _ _ hp.wk vp.wk hs.wk Prf.hyp0
  ipra_simpa_inst [subst_gapLaw] using all.allE k

private theorem exp_real_congr (u : PTm n) {i j : PTm n} (e : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] fstT (scalarSum u i) ≐ fstT (scalarSum u j) := by
  ipra_congr (fstT (scalarSum (var 0) (var 1)) : PTm 2) with [.eqRefl u,e]
    using [subst_fstT, subst_scalarSum]

/-- At a common live Taylor cutoff, a bound on a positive exponential
difference bounds the original argument difference by the same error. -/
theorem finite_upper_reflection (u v K A D : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u ⋏ positive u) (hv : Γ ⊢[PRAAx] canonical v ⋏ positive v)
    (hK : Γ ⊢[PRAAx] le one K)
    (cmp : Γ ⊢[PRAAx] upper (fstT (scalarSum u K)) (fstT (scalarSum v K)) A D) :
    Γ ⊢[PRAAx] upper (fstT u) (fstT v) A D := by
  refine .orE (total (fstT u) (fstT v)) ?_ ?_
  · exact upper_of_order _ _ _ _ Prf.hyp0
  · let Δ := rationalLE (fstT v) (fstT u) :: Γ
    let B := fstT (scalarSum v K)
    let C := fstT (scalarSum u K)
    have k : Δ ⊢[PRAAx] succ (pred K) ≐ K := (Common.pos_of_one_le hK).eqSymm.wk
    have slope : Δ ⊢[PRAAx] rationalLE (add (fstT u) B) (add (fstT v) C) :=
      rationalLE_congr (add_congr (.eqRefl _) (exp_real_congr v k)) (add_congr (.eqRefl _) (exp_real_congr u k))
        (gap u v (pred K) hu.wk hv.wk Prf.hyp0)
    have offset := add_upper_order_right (Γ := Δ) cmp.wk (reflexive (fstT v))
    have same := upper_congr (add_commutative C (fstT v)) (add_commutative B (fstT v)) (.eqRefl _) (.eqRefl _) offset
    exact upper_congr (add_negative_cancel _ B hu.andE₁.andE₂.andE₁.wk)
      (add_negative_cancel _ B hv.andE₁.andE₂.andE₁.wk) (.eqRefl _) (.eqRefl _)
      (add_upper_order_right (upper_order_left _ _ _ _ _ slope same) (reflexive (negative B)))

private theorem reflect_sample (f g : PR 2) (R x y p : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (hg : Γ ⊢[PRAAx] input g R y)
    (fr : Γ ⊢[PRAAx] realSamples f x) (gr : Γ ⊢[PRAAx] realSamples g y)
    (fp : Γ ⊢[PRAAx] positiveSamples f x) (gp : Γ ⊢[PRAAx] positiveSamples g y)
    (ord : Γ ⊢[PRAAx] realOrder (nameF f) (nameF g) (data R x) (data R y)) :
    Γ ⊢[PRAAx] upper (fstT (ap2 f p x)) (fstT (ap2 g p y)) (num 6) (unit p) := by
  let t := inputPrecision R p
  let u := ap2 f t x
  let v := ap2 g t y
  have hp := unit_positive (Γ := Γ) p
  have a := (congrFst (sample_at (Γ := Γ) f R p x))
  have b := (congrFst (sample_at (Γ := Γ) g R p y))
  have cmp := upper_congr a b (.eqRefl _) (.eqRefl _)
    (upper_two_errors_same hp (real_order_at _ _ _ _ p p ord))
  have here := finite_upper_reflection u v (index R p) two (unit p)
    (.andI (real_sample_at f x t fr).andE₁ (positive_at f x t fp))
    (.andI (real_sample_at g y t gr).andE₁ (positive_at g y t gp))
    (original_cutoff_positive R p) cmp
  have pt : Γ ⊢[PRAAx] le p t := le_trans (le_add_right p (num 4)) (le_add_right _ _)
  have retime (F : PR 2) (z : PTm n) (hF : Γ ⊢[PRAAx] input F R z) :
      Γ ⊢[PRAAx] RationalValueBounds.radius (fstT (ap2 F p z)) (fstT (ap2 F t z)) two (unit p) := by
    have d := GaussianRationalDistanceOrder.distance_at_earlier_precisions p p p t (le_refl p) pt
      (point_at F z p t hF.andE₁)
    have near := scalar_coordinate_distance _ _ _ _ (GaussianRationalHorner.positive_product _ _ hp hp) d
    exact RationalValueBounds.radius_of_upper _ _ _ _
      (upper_two_errors_same hp (upper_of_radius _ _ _ _ near))
      (upper_two_errors_same hp (upper_of_radius _ _ _ _ (RationalValueBounds.radius_symmetric _ _ _ _ near)))
  have l := upper_of_radius _ _ _ _ (retime f x hf)
  have r := upper_of_radius _ _ _ _ (RationalValueBounds.radius_symmetric _ _ _ _ (retime g y hg))
  exact upper_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (upper_triangle_same hp (upper_triangle_same hp l here) r)

/-- The actual named exponential reflects independent-clock real order
on regular real names with nonnegative original observations. -/
theorem exponential_reflects_order (f g : PR 2) (R S x y : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (hg : Γ ⊢[PRAAx] input g S y)
    (fr : Γ ⊢[PRAAx] realSamples f x) (gr : Γ ⊢[PRAAx] realSamples g y)
    (fp : Γ ⊢[PRAAx] positiveSamples f x) (gp : Γ ⊢[PRAAx] positiveSamples g y)
    (ord : Γ ⊢[PRAAx] realOrder (nameF f) (nameF g) (data R x) (data S y)) :
    Γ ⊢[PRAAx] realOrder f g x y := by
  let U := R+S
  have fw := GaussianExponentialRadiusIndependence.input_widen f R U x hf (le_add_right _ _)
  have gw := GaussianExponentialRadiusIndependence.input_widen g S U y hg (le_add_left _ _)
  have wide := GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (GaussianNameEquivalence.cross_symm _ _ _ _ (GaussianExponentialRadiusIndependence.same_input_cross f R U x hf fw))
    (GaussianExponentialRadiusIndependence.same_input_cross g S U y hg gw) ord
  apply order_from_envelope _ _ _ _ (num 6) hf.andE₁ hg.andE₁
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let sh (a : PTm n) := Syn.shift a
  have fw' : Δ ⊢[PRAAx] input f (sh U) (sh x) := by simpa [Δ, sh, Fm.shift, Syn.shift] using fw.shift
  have gw' : Δ ⊢[PRAAx] input g (sh U) (sh y) := by simpa [Δ, sh, Fm.shift, Syn.shift] using gw.shift
  have fr' : Δ ⊢[PRAAx] realSamples f (sh x) := by simpa [Δ, sh, Fm.shift, Syn.shift] using fr.shift
  have gr' : Δ ⊢[PRAAx] realSamples g (sh y) := by simpa [Δ, sh, Fm.shift, Syn.shift] using gr.shift
  have fp' : Δ ⊢[PRAAx] positiveSamples f (sh x) := by simpa [Δ, sh, Fm.shift, Syn.shift] using fp.shift
  have gp' : Δ ⊢[PRAAx] positiveSamples g (sh y) := by simpa [Δ, sh, Fm.shift, Syn.shift] using gp.shift
  have w : Δ ⊢[PRAAx] realOrder (nameF f) (nameF g) (data (sh U) (sh x)) (data (sh U) (sh y)) := by
    simpa [Δ, sh, Fm.shift, Syn.shift] using wide.shift
  simpa only [GaussianNamedRealOrderEnvelope.envelope, Δ, sh, Syn.shift, GaussianCoefficientNameBounds.subst_unit,
    num, two, one, PTm.subst_succ, PTm.subst_zero] using
    reflect_sample f g (sh U) (sh x) (sh y) (var 0) fw' gw' fr' gr' fp' gp' w

end LeanProofs.IPRA.Analysis.GaussianPositiveExponentialOrderReflection
