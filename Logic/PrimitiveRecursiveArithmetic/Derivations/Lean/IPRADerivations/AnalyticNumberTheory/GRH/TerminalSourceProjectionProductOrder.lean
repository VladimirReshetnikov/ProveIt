import IPRADerivations.AnalyticNumberTheory.GRH.TerminalSourceProjectedCoordinates
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderEnvelope
import IPRADerivations.Analysis.Names.Scaling.GaussianNaturalScaleProductName
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper
import IPRADerivations.Analysis.Optimization.Convexity.Secants.RationalConvexSecants
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianExponentialRealPartMajorant
import IPRADerivations.Analysis.Euler.VerticalBounds.Integrands.GaussianEulerVerticalRealSamples

/-!
# The named bound for the original finite projection

A bound at each original coordinate sample induces a named real order against
the chain exponential multiplied by the exact factor from the class count and
group order. The sample precision pays for the original product program.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectionProductOrder

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceProjectedCoordinates (projectedCoordinates projectionFactor subst_projectionFactor
  projectionInputs source_projected_norm_bound)
open TerminalSourceShortNorm (sourceShortNorm)
open GaussianRadiusExponentialName (nameF data input name_regular)
open GaussianNaturalScaleProductName (productF productData subst_productData)
open GaussianNamedRealOrderEnvelope (envelope order_from_envelope)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at)
open GaussianEuclideanDistanceName (pointCN fraction fraction_represents)
open GaussianRationalNaturalScale (natScale naturalPoint natScale_as_product)
open GaussianNameArithmetic (multiplyModulus multiply_fast)
open GaussianGammaCanonicalExponent (constantF constant_regular constant_at)
open GaussianRationalHorner (canonical)
open RationalGaussianEmbedding (embed axis canonical_axis_roundtrip)
open RationalConvexSecants (scale)
open RationalArithmetic (add multiply_guard)
open RationalValueBounds (upper upper_of_radius upper_congr upper_triangle_same)
open RationalArgmin (rationalLE rationalLE_congr denominator_positive)
open RationalSupMetric (numeratorOf denominatorOf)
open PolynomialBisection (zle_scale_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def productCost (f : PR 2) (t x : PTm n) : PTm n :=
  multiplyModulus constantF f (naturalPoint t) x+one

ipra_subst productCost

private theorem sample_error (f : PR 2) (t x p : PTm n) (h : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded (ap2 (productF f) p (productData f t x))
      (natScale t (ap2 f p x)) (productCost f t x) (unit p) :=
  GaussianRationalDistanceOrder.distance_congr (.eqRefl _)
    ((GaussianRationalSyntheticDivision.qmul_congr (constant_at p (naturalPoint t))
      (.eqRefl (ap2 f p x))).eqTrans (natScale_as_product _ _).eqSymm) (.eqRefl _) (.eqRefl _)
    (GaussianNameRingLaws.multiply_sample_error constantF f (naturalPoint t) x p (constant_regular _) h)

private theorem upper_of_add_order (a b A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] rationalLE a (add b (fraction A B))) : Γ ⊢[PRAAx] upper a b A B := by
  let P := denominatorOf a
  let Q := denominatorOf b
  let c := add b (fraction A B)
  let C := denominatorOf c
  let x := numeratorOf a
  let y := numeratorOf b
  let u := numeratorOf c
  have ha := RationalRepresentations.represents_self (Γ := Γ) a
  have hb := RationalRepresentations.represents_self (Γ := Γ) b
  have ep := ZT.toZ_eq (RationalRepresentations.represents_add b (fraction A B) y (ZT.ofNat A) Q B hb
    (fraction_represents _ _ hB))
  have eo := natEq (eq_add_of_le h)
  apply RationalRepresentedUpper.from_signed _ _ _ _ P Q _ _ (denominator_positive a) (denominator_positive b) ha hb
  apply zle_scale_cancel (c := C) (denominator_positive c)
  apply zle_of_toZ (Q*B*monus (RationalArgmin.left c a) (RationalArgmin.left a c))
  simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat] at ep ⊢
  unfold RationalArgmin.left at eo ⊢
  simp only [ZT.toZ] at ep ⊢
  dsimp only [P,Q,x,y,u,C,c] at ep ⊢
  ipra_simps
  linear_combination -𝔞(P)*ep-𝔞(Q)*𝔞(B)*eo

private theorem real_nat_scale (W q : PTm n) (h : Γ ⊢[PRAAx] canonical q ⋏ axis q) :
    Γ ⊢[PRAAx] fstT (natScale W q) ≐ scale W (fstT q) := by
  let z := scale W (fstT q)
  have e := (natScale_as_product (Γ := Γ) W q).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr (GaussianExponentialRealPartMajorant.embed_natural W).eqSymm
      (canonical_axis_roundtrip q h.andE₁ h.andE₂).eqSymm).eqTrans
      (RationalGaussianEmbedding.embed_multiply _ _).eqSymm)
  exact (congrFst e).eqTrans ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point z (multiply_guard _ _)))

private theorem scaled_upper_at (g : PR 2) (p W x y E : PTm n) (hf : Γ ⊢[PRAAx] pointCN g y)
    (hr : Γ ⊢[PRAAx] realSamples g y)
    (h : Γ ⊢[PRAAx] rationalLE x (scale W (add (fstT (ap2 g p y)) (fraction E (unit p))))) :
    Γ ⊢[PRAAx] upper x (fstT (ap2 (productF g) p (productData g W y)))
      (W*E+productCost g W y) (unit p) := by
  let q := ap2 g p y
  have hp := unit_positive (Γ := Γ) p
  have source : Γ ⊢[PRAAx] scale W (add (fstT q) (fraction E (unit p))) ≐
      add (scale W (fstT q)) (fraction (W*E) (unit p)) :=
    (RationalAlgebra.multiply_add _ _ _).eqTrans (RationalAlgebra.add_congr (.eqRefl _)
      (RationalNonnegativePowers.nat_mul_fraction hp (.eqRefl _)))
  have bound := upper_of_add_order _ _ _ _ hp
    (rationalLE_congr (.eqRefl _) source h)
  have finite := upper_congr (.eqRefl _) (real_nat_scale W q (real_sample_at g y p hr)).eqSymm
    (.eqRefl _) (.eqRefl _) bound
  have variation := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ hp (sample_error g W y p hf)
  exact upper_triangle_same hp finite (upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hp variation))

/-- The literal finite projection estimate gives a named bound by its natural factor times
 the chain exponential. The chain estimates may pay a uniform dyadic observation allowance. -/
theorem source_projection_product_order (norm g : PR 2) (F c b N k q j radius x z E : PTm n) (P : PTm (n+1))
    (hj : Γ ⊢[PRAAx] lt j k) (hn : Γ ⊢[PRAAx] pointCN norm x)
    (hg : Γ ⊢[PRAAx] input g radius z) (hr : Γ ⊢[PRAAx] realSamples g z)
    (read : Γ.map Fm.shift ⊢[PRAAx] fstT (ap2 norm (var 0) (Syn.shift x)) ≐
      sourceShortNorm (Syn.shift F) (projectedCoordinates P (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift q))
        (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (Syn.shift j))
    (finite : Γ.map Fm.shift ⊢[PRAAx] projectionInputs (Syn.shift F) P (Syn.shift c) (Syn.shift b) (Syn.shift N)
      (Syn.shift q) (Syn.shift j) (add (fstT (ap2 (nameF g) (var 0) (data (Syn.shift radius) (Syn.shift z))))
        (fraction (Syn.shift E) (unit (var 0))))) :
    Γ ⊢[PRAAx] realOrder norm (productF (nameF g)) x (productData (nameF g) (projectionFactor c q) (data radius z)) := by
  let W := projectionFactor c q
  let v := data radius z
  let K := W*E+productCost (nameF g) W v
  have reg := name_regular g radius z hg
  have scaled := multiply_fast constantF (nameF g) (naturalPoint W) v (constant_regular _) reg
  apply order_from_envelope norm (productF (nameF g)) x (productData (nameF g) W v) K hn scaled
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let sh (v : PTm n) := Syn.shift v
  let p : PTm (n+1) := var 0
  let U := data (sh radius) (sh z)
  have hg' : Δ ⊢[PRAAx] input g (sh radius) (sh z) := by simpa [Δ, sh, Fm.shift, Syn.shift] using hg.shift
  have hr' : Δ ⊢[PRAAx] realSamples g (sh z) := by simpa [Δ, sh, Fm.shift, Syn.shift] using hr.shift
  have bound := source_projected_norm_bound (sh F) P (sh c) (sh b) (sh N) (sh k) (sh q) (sh j) _ (Order.shift_lt hj) finite
  have upper := scaled_upper_at (nameF g) p (projectionFactor (sh c) (sh q)) (fstT (ap2 norm p (sh x))) U (sh E)
    (name_regular g (sh radius) (sh z) hg') (GaussianEulerVerticalRealSamples.original_exponential_real_samples _ _ _ hr')
    (rationalLE_congr read.eqSymm (.eqRefl _) bound)
  simpa only [envelope, Δ, sh, p, W, K, v, U, Syn.shift, subst_productData, subst_projectionFactor,
    GaussianRadiusExponentialName.subst_data, subst_productCost, PTm.subst_add, PTm.subst_mul] using upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectionProductOrder
