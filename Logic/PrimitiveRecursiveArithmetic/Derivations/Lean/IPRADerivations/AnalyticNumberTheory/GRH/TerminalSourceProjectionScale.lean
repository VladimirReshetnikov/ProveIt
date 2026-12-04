import IPRADerivations.AnalyticNumberTheory.GRH.TerminalSourceProjectionLogCharge
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScaleOrder

/-!
# Absorb the projection charge at the original source scale

The source uses `x = exp logX = natX`. The named exponential powers
agree with the literal powers of that integer. With `2 ≤ natX`, the
class term and four copies of the group logarithm fit under `x^99`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectionScale

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceProjectionLogCharge (groupChargeF groupChargeData combinedChargeF combinedChargeData)
open GaussianPositiveRationalLogarithm (logF data source name_regular)
open GaussianBoundedIntegerExponentialStages (expF expData)
open GaussianEuclideanDistanceName (pointCN)
open GaussianNamedPositiveExponentialOrder (realOrder subst_realOrder real_order_at scalar_coordinate_distance)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_to_diagonal)
open GaussianNaturalScaleProductName (productF productData subst_productData)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_represents natural_point_add
  natural_point_mul natScale natScale_as_product)
open GaussianNameArithmetic (addF addData add_fast add_equivalent multiplyModulus subst_multiplyModulus)
open GaussianNamedRealOrderEnvelope (order_from_envelope envelope)
open GaussianNamedRealOrderTransport (transport)
open GaussianGammaEulerRationalLogOrder (add_order)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalValueBounds (upper_of_order upper_congr upper_two_errors_same upper_of_radius upper_triangle_same)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "four" => num 4

/-- The projection-charge arithmetic at the original native integer scale. -/
theorem native_projection_charge (X : PTm n) (hx : Γ ⊢[PRAAx] le two X) :
    Γ ⊢[PRAAx] le (pw X (num 30)+four*pw X (num 32)) (pw X (num 99)) := by
  let P := pw X (num 32)
  have x₁ := le_trans (Common.one_le_succ (Γ := Γ) one) hx
  have lesser : Γ ⊢[PRAAx] le (pw X (num 30)) P :=
    pw_le_pw_exp x₁ (le_of_eq_add (d := two) (by ipra_ring))
  have first : Γ ⊢[PRAAx] le (pw X (num 30)+four*P) ((num 5)*P) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_right (four*P) lesser)
  have sq : Γ ⊢[PRAAx] pw two two ≐ num 4 :=
    (pw_succ two one).eqTrans ((congrMul (pw_one two) (.eqRefl two)).eqTrans (by ipra_ring))
  have cube : Γ ⊢[PRAAx] pw two (num 3) ≐ num 8 :=
    (pw_succ two two).eqTrans ((congrMul sq (.eqRefl two)).eqTrans (by ipra_ring))
  have small : Γ ⊢[PRAAx] le (num 5) (pw X (num 3)) :=
    le_trans (le_congr (.eqRefl _) cube.eqSymm (le_of_eq_add (d := num 3) (by ipra_ring)))
      (pw_le_pw (num 3) hx)
  have reserve : Γ ⊢[PRAAx] le (num 5) (pw X (num 67)) :=
    le_trans small (pw_le_pw_exp x₁ (le_of_eq_add (d := num 64) (by ipra_ring)))
  have split : Γ ⊢[PRAAx] pw X (num 99) ≐ P*pw X (num 67) :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 99 ≐ num 32+num 67) (.eqRefl X)).eqTrans
      (pw_add X (num 32) (num 67))
  exact le_trans first (le_congr (.eqRefl _) ((mul_comm _ _).eqTrans split.eqSymm) (mul_le_mul_right P reserve))

private theorem natural_real (x : PTm n) : Γ ⊢[PRAAx] fstT (naturalPoint x) ≐ natCode x :=
  (congrFst (GaussianExponentialRealPartMajorant.embed_natural x).eqSymm).eqTrans
    ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))))

private theorem natural_constant_order (x y : PTm n) (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] realOrder constantF constantF (naturalPoint x) (naturalPoint y) := by
  refine .allI (.allI ?_)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let sh (t : PTm n) := Syn.shift (Syn.shift t)
  let p : PTm (n+2) := var 1
  let q : PTm (n+2) := var 0
  have left := (congrFst (constant_at (Γ := Δ) p (naturalPoint (sh x)))).eqTrans (natural_real (sh x))
  have right := (congrFst (constant_at (Γ := Δ) q (naturalPoint (sh y)))).eqTrans (natural_real (sh y))
  have raw := upper_of_order _ _ (unit p+unit q) (unit p*unit q)
    (natCode_order (sh x) (sh y) (Order.shift_le (Order.shift_le h)))
  simpa only [realOrder, Δ, sh, p, q, Syn.shift, subst_naturalPoint] using
    upper_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) raw

private theorem natural_constant_sum (x y : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent (addF constantF constantF) constantF
      (addData (naturalPoint x) (naturalPoint y)) (naturalPoint (x+y)) := by
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _
    (add_fast constantF constantF _ _ (constant_regular _) (constant_regular _)) (constant_regular _)
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let p : PTm (n+1) := var 0
  let k := GaussianFastValueCut.exponent two p
  let u := naturalPoint (Syn.shift x)
  let v := naturalPoint (Syn.shift y)
  have read := GaussianNameArithmetic.add_at (Γ := Δ) constantF constantF u v p
  have raw := qadd_congr (constant_at (Γ := Δ) k u) (constant_at (Γ := Δ) k v)
  have recoded := (GaussianNameArithmetic.recode_congr raw).eqTrans
    (GaussianExponentialReference.recode_fixed _ (GaussianRationalHorner.qadd_canonical _ _))
  have e := natural_point_add (Γ := Δ) (Syn.shift x) (Syn.shift y)
  simpa only [GaussianNameConjugation.pointwiseEqual, Δ, p, u, v, Syn.shift,
    GaussianNameArithmetic.subst_addData, subst_naturalPoint, PTm.subst_add] using
    (read.eqTrans (recoded.eqTrans (e.eqTrans (constant_at p _).eqSymm)))

private def scaleCost (f : PR 2) (t z : PTm n) : PTm n :=
  multiplyModulus constantF f (naturalPoint t) z+one+t*two

ipra_subst scaleCost [subst_multiplyModulus, subst_naturalPoint, PTm.subst_succ, PTm.subst_zero]

private theorem scaled_order_at (f : PR 2) (t z Y p : PTm n)
    (reg : Γ ⊢[PRAAx] pointCN f z) (h : Γ ⊢[PRAAx] realOrder f constantF z (naturalPoint Y)) :
    Γ ⊢[PRAAx] RationalValueBounds.upper (fstT (ap2 (productF f) p (productData f t z)))
      (fstT (ap2 constantF p (naturalPoint (t*Y)))) (scaleCost f t z) (unit p) := by
  let b := ap2 f p z
  let c := ap2 constantF p (naturalPoint Y)
  have hp := unit_positive (Γ := Γ) p
  have common := upper_two_errors_same hp (real_order_at f constantF z (naturalPoint Y) p p h)
  have scaled := GaussianRationalNaturalScaleOrder.scale_upper t b c two (unit p) common
  have read := (natScale_as_product (Γ := Γ) t c).eqTrans ((qmul_congr (.eqRefl _) (constant_at p _)).eqTrans
    ((natural_point_mul t Y).eqTrans (constant_at p _).eqSymm))
  have err := GaussianNameRingLaws.multiply_sample_error constantF f (naturalPoint t) z p (constant_regular _) reg
  have raw := (qmul_congr (constant_at (Γ := Γ) p (naturalPoint t)) (.eqRefl b)).eqTrans
    (natScale_as_product t b).eqSymm
  have perturb := GaussianRationalDistanceOrder.distance_congr (.eqRefl _) raw (.eqRefl _) (.eqRefl _) err
  exact upper_triangle_same hp (upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hp perturb))
    (upper_congr (.eqRefl _) (congrFst read) (.eqRefl _) (.eqRefl _) scaled)

private theorem scaled_order_to_natural (f : PR 2) (t z Y : PTm n)
    (reg : Γ ⊢[PRAAx] pointCN f z) (h : Γ ⊢[PRAAx] realOrder f constantF z (naturalPoint Y)) :
    Γ ⊢[PRAAx] realOrder (productF f) constantF (productData f t z) (naturalPoint (t*Y)) := by
  have hf := GaussianNameArithmetic.multiply_fast constantF f (naturalPoint t) z (constant_regular _) reg
  apply order_from_envelope (productF f) constantF (productData f t z) (naturalPoint (t*Y))
    (scaleCost f t z) hf (constant_regular _)
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let sh (x : PTm n) := Syn.shift x
  have h' : Δ ⊢[PRAAx] realOrder f constantF (sh z) (naturalPoint (sh Y)) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realOrder, subst_naturalPoint] using h.shift
  simpa only [envelope, Δ, sh, Syn.shift, subst_productData, subst_naturalPoint, subst_scaleCost, PTm.subst_mul] using
    scaled_order_at f (sh t) (sh z) (sh Y) (var 0) (GaussianEuclideanDistanceName.shift_pointCN reg) h'

/-- The finite scale absorbs the exact group logarithm into the original
`x^99` budget, through named order of the original addition and product. -/
theorem projection_budget_at_native_scale (X G : PTm n)
    (hx : Γ ⊢[PRAAx] le two X) (hg : Γ ⊢[PRAAx] le one G)
    (hlog : Γ ⊢[PRAAx] realOrder logF constantF (data G one) (naturalPoint (pw X (num 32)))) :
    Γ ⊢[PRAAx] realOrder (combinedChargeF constantF) constantF
      (combinedChargeData G (naturalPoint (pw X (num 30)))) (naturalPoint (pw X (num 99))) := by
  let A := pw X (num 30)
  let B := four*pw X (num 32)
  let Z := naturalPoint (pw X (num 99))
  have regular := name_regular G one (.andI hg (le_refl one))
  have group := scaled_order_to_natural logF four (data G one) (pw X (num 32)) regular hlog
  have equalOrder := GaussianGammaEulerRationalLogOrder.order_refl (Γ := Γ) constantF (naturalPoint A) (constant_regular _)
  have sum := add_order constantF constantF groupChargeF constantF (naturalPoint A) (naturalPoint A)
    (groupChargeData G) (naturalPoint B) equalOrder group
  have rest := transport (addF constantF constantF) constantF constantF constantF
    (addData (naturalPoint A) (naturalPoint B)) (naturalPoint (A+B)) Z Z
    (natural_constant_sum A B) (cross_refl _ _ (constant_regular Z))
    (natural_constant_order (A+B) (pw X (num 99)) (native_projection_charge X hx))
  exact order_trans _ _ _ _ _ _ sum rest

/-- The existing bounded exponential program at the literal power degree. -/
def powerData (m R z : PTm n) : PTm n := expData m m R z

/-- The original identity `exp logX = natX` fixes every named scale power. -/
theorem scale_power_at_native (f : PR 2) (X m R z : PTm n)
    (hf : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input f R z)
    (sourceIdentity : Γ ⊢[PRAAx] crossEquivalent (GaussianRadiusExponentialName.nameF f) constantF
      (GaussianRadiusExponentialName.data R z) (naturalPoint X)) :
    Γ ⊢[PRAAx] crossEquivalent (expF f) constantF (powerData m R z) (naturalPoint (pw X m)) := by
  let x := naturalPoint X
  have packet : Γ ⊢[PRAAx] GaussianBoundedIntegerExponentialStages.input f R z x X :=
    .andI hf (.andI sourceIdentity (GaussianNamedNaturalScale.natural_point_bound X))
  have read := GaussianBoundedIntegerExponential.integer_power_cross f m R z x X packet
  have exactPower : Γ ⊢[PRAAx] GaussianRationalReciprocal.power x m ≐ naturalPoint (pw X m) :=
    GaussianRationalHorner.canonical_unique _ _ _ one (GaussianRationalReciprocal.power_canonical _ _)
      (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)) (le_refl one)
      (GaussianExponentialDiskMajorant.natural_power_represents X m) (natural_point_represents _)
  exact cross_trans _ _ _ _ _ _ read (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ exactPower)

/-- Named `x^30 + 4 log G ≤ x^99` with the original `exp logX = natX`
identity and the upstream group bound named as `log G ≤ x^32`. -/
theorem projection_budget_at_exp_scale (f : PR 2) (X G R z : PTm n)
    (hx : Γ ⊢[PRAAx] le two X) (hg : Γ ⊢[PRAAx] le one G)
    (hf : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input f R z)
    (sourceIdentity : Γ ⊢[PRAAx] crossEquivalent (GaussianRadiusExponentialName.nameF f) constantF
      (GaussianRadiusExponentialName.data R z) (naturalPoint X))
    (hlog : Γ ⊢[PRAAx] realOrder logF (expF f) (data G one) (powerData (num 32) R z)) :
    Γ ⊢[PRAAx] realOrder (combinedChargeF (expF f)) (expF f)
      (combinedChargeData G (powerData (num 30) R z)) (powerData (num 99) R z) := by
  let P := expF f
  let a := powerData (num 30) R z
  let A := naturalPoint (pw X (num 30))
  let H := groupChargeF
  let y := groupChargeData G
  have logRegular := name_regular G one (.andI hg (le_refl one))
  have groupRegular := GaussianNameArithmetic.multiply_fast constantF logF (naturalPoint four) (data G one)
    (constant_regular _) logRegular
  have read := scale_power_at_native f X (num 30) R z hf sourceIdentity
  have bound := scale_power_at_native f X (num 32) R z hf sourceIdentity
  have cap := scale_power_at_native f X (num 99) R z hf sourceIdentity
  have reg : Γ ⊢[PRAAx] pointCN P a :=
    GaussianRadiusExponentialName.name_regular _ _ _
      (GaussianBoundedIntegerExponentialSample.stage_input f (num 30) (num 30) R z hf (le_refl _))
  have hlog' := transport logF logF P constantF (data G one) (data G one) (powerData (num 32) R z)
    (naturalPoint (pw X (num 32))) (cross_refl _ _ logRegular) bound hlog
  have sum := add_equivalent P constantF H H a A y y reg (constant_regular _) groupRegular groupRegular
    (cross_to_diagonal _ _ _ _ read) (cross_to_diagonal _ _ _ _ (cross_refl _ _ groupRegular))
  exact transport (combinedChargeF P) (combinedChargeF constantF) constantF P
    (combinedChargeData G a) (combinedChargeData G A) (naturalPoint (pw X (num 99))) (powerData (num 99) R z)
    sum (cross_symm _ _ _ _ cap) (projection_budget_at_native_scale X G hx hg hlog')


/-- The logarithm of the original native scale supplies the source identity
directly, yielding the same charge bound with its computed names. -/
theorem projection_budget_at_natural_log_scale (X G : PTm n)
    (hx : Γ ⊢[PRAAx] le two X) (hg : Γ ⊢[PRAAx] le one G) :
    let R := GaussianPositiveRationalLogarithm.radius X one
    let z := data X one
    (Γ ⊢[PRAAx] realOrder logF (expF logF) (data G one) (powerData (num 32) R z)) →
    (Γ ⊢[PRAAx] realOrder (combinedChargeF (expF logF)) (expF logF)
      (combinedChargeData G (powerData (num 30) R z)) (powerData (num 99) R z)) := by
  intro R z hlog
  have hs : Γ ⊢[PRAAx] source X one := .andI (le_trans (Common.one_le_succ one) hx) (le_refl one)
  exact projection_budget_at_exp_scale logF X G R z hx hg
    (GaussianPositiveRationalLogarithm.exponential_input X one hs)
    (GaussianPositiveRationalLogarithm.exponential_fraction X one hs) hlog

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectionScale
