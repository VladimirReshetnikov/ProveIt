import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamard
import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianBoundedIntegerExponentialSample
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianSignedNameExponentialOrder
import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedRealOrderTransport
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-!
# The weighted Gram covolume from named column bounds

A closed rational column cap is recovered by increasing the exponential
observation by its two dyadic observation errors. The shared finite
Hadamard bound then applies, and the original exponential prefix error
pays for the increase before the auxiliary precision is eliminated.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramNamedCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram subst_weightedGram)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue normBody)
open TerminalRowGramHadamard (weighted_gram_hadamard)
open TerminalRowGramHadamardSchedule (columnCaps)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianNamedPositiveExponentialOrder (realOrder subst_realOrder real_order_at scalar_coordinate_distance)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianRadiusExponentialName (input)
open GaussianBoundedIntegerExponentialStages (expF expData subst_expData point majorant)
open GaussianBoundedIntegerExponentialSample (prefix_error point_bound sampleBudget stage_input)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open RationalGaussianEmbedding (axis_roundtrip embed embed_add embed_canonical embed_from_representation native)
open RationalArithmetic (add add_guard order_of_representations)
open RationalArgmin (rationalLE denominator_positive)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalValueBounds (upper upper_congr upper_two_errors_same upper_of_radius upper_order_left upper_triangle)
open GaussianRationalMetric (bounded distanceBounded bounded_of_cleared)
open GaussianRationalReciprocal (power bound_congr)
open GaussianRationalHorner (qadd positive_product)
open GaussianNamedRealOrderTransport (upperSlack precision remove_upper_slack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The data of the exponential of one copy of the original logarithmic cap. -/
def singleData (N R y : PTm n) : PTm n := expData (succ N) one R y

/-- The actual exponential of the original logarithmic cap multiplied by the column count. -/
def volumeData (N R y : PTm n) : PTm n := expData (succ N) N R y

/-- The rational real component at an original unit-exponential observation. -/
def capAt (f : PR 2) (p N R y : PTm n) : PTm n := fstT (ap2 (expF f) p (singleData N R y))

ipra_subst singleData [subst_expData, PTm.subst_succ, PTm.subst_zero]
ipra_subst volumeData [subst_expData, PTm.subst_succ]
ipra_subst capAt [subst_fstT, subst_ap2, subst_singleData]

def namedColumnCaps (f : PR 2) (w : PTm 2) (A b N x R y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ realOrder constantF (expF f)
    (embed (diagonalValue w (Syn.shift A) (Syn.shift b) (Syn.shift x) (var 0)))
    (singleData (Syn.shift N) (Syn.shift R) (Syn.shift y)))

ipra_subst namedColumnCaps [subst_lt, subst_realOrder, RationalGaussianEmbedding.subst_embed,
  subst_diagonalValue, subst_singleData, Syn.subst_shift, Syn.shift_subst, Syn.subst_var]

/-- Raise the literal exponential observation by the finite column error. -/
def raisedCapWith (f : PR 2) (t N R y allowance : PTm n) : PTm n :=
  add (capAt f t N R y) (fraction allowance (unit t))

def raisedCap (f : PR 2) (t N R y : PTm n) : PTm n := raisedCapWith f t N R y two

/-- Taylor error paid for using a cap with the indicated observation allowance. -/
def volumeBudget (N R allowance : PTm n) : PTm n :=
  sampleBudget (succ N) N R (majorant (succ N) R+allowance) allowance

ipra_subst volumeBudget [GaussianBoundedIntegerExponentialSample.subst_sampleBudget,
  GaussianBoundedIntegerExponentialStages.subst_majorant]

/-- A one-sided observation bound gives exact rational order after adding its allowance. -/
theorem order_of_upper_fraction (a b A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] upper a b A B) : Γ ⊢[PRAAx] rationalLE a (add b (fraction A B)) := by
  let P := denominatorOf a
  let Q := denominatorOf b
  let u := numeratorOf a
  let v := numeratorOf b
  have ha := RationalRepresentations.represents_self (Γ := Γ) a
  have hb := RationalRepresentations.represents_self (Γ := Γ) b
  have hv := RationalRepresentations.represents_add b (fraction A B) v (ZT.ofNat A) Q B hb
    (fraction_represents A B hB)
  have hu := RationalRepresentedUpper.to_signed a b u v P Q A B ha hb h
  apply order_of_representations a _ u (v*ZT.ofNat B+(ZT.ofNat A)*ZT.ofNat Q) P (Q*B)
    ha hv (denominator_positive a) (positive_product _ _ (denominator_positive b) hB)
  apply zle_of_toZ (PolynomialBisection.slack (RationalRepresentedUpper.left u Q B)
    (RationalRepresentedUpper.right v P Q A B))
  have e := zle_toZ hu
  simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right, ZT.toZ_add,
    ZT.toZ_mul, ZT.toZ_ofNat, PolynomialBisection.slack, IPRA.Q.mk_mul, map_mul] at e ⊢
  linear_combination e

/-- Every observation of a constant named diagonal reads the exact rational norm. -/
theorem diagonal_constant_at (w : PTm 2) (p A b x i : PTm n) :
    Γ ⊢[PRAAx] fstT (ap2 constantF p (embed (diagonalValue w A b x i))) ≐ diagonalValue w A b x i :=
  (congrFst (constant_at p _)).eqTrans ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
    (RationalFiniteSum.sum_well_formed (normBody w) b (pairT A (pairT x (pairT i i))))))

private theorem raised_caps (f : PR 2) (w : PTm 2) (t A b N x R y : PTm n)
    (hc : Γ ⊢[PRAAx] namedColumnCaps f w A b N x R y) :
    Γ ⊢[PRAAx] columnCaps w A b N x (raisedCap f t N R y) := by
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  let d := diagonalValue w (sh A) (sh b) (sh x) (var 0)
  have c' : Δ ⊢[PRAAx] namedColumnCaps f w (sh A) (sh b) (sh N) (sh x) (sh R) (sh y) := by
    simpa only [Δ, sh, Syn.shift, Fm.shift, subst_namedColumnCaps] using hc.shift.wk (ψ := lt (var 0) (sh N))
  have inst : Δ ⊢[PRAAx] lt (var 0) (sh N) ⟶ realOrder constantF (expF f) (embed d) (singleData (sh N) (sh R) (sh y)) := by
    ipra_simpa_inst [namedColumnCaps, d, Fm.subst_imp, subst_lt, subst_realOrder, RationalGaussianEmbedding.subst_embed,
      subst_diagonalValue, subst_singleData] using c'.allE (var 0)
  have cmp := real_order_at _ _ _ _ (sh t) (sh t) (inst.impE Prf.hyp0)
  have first := diagonal_constant_at (Γ := Δ) w (sh t) (sh A) (sh b) (sh x) (var 0)
  have cmp' := upper_two_errors_same (unit_positive (sh t))
    (upper_congr first (.eqRefl _) (.eqRefl _) (.eqRefl _) cmp)
  have raised := order_of_upper_fraction _ _ _ _ (unit_positive (sh t)) cmp'
  simpa only [d, Δ, sh, raisedCap, raisedCapWith, capAt, Syn.shift, RationalArithmetic.subst_add, GaussianEuclideanDistanceName.subst_fraction,
    GaussianCoefficientNameBounds.subst_unit, subst_fstT, subst_ap2, subst_singleData, two, one, PTm.subst_succ, PTm.subst_zero] using raised

private theorem fraction_bounded (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] bounded (embed (fraction A B)) A B := by
  apply bounded_of_cleared _ _ B _ _ hB hB (embed_from_representation _ _ _ (fraction_represents A B hB))
  have e : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (native (ZT.ofNat A)) ≐ A*A := by
    apply deriveNat
    rw [native, ComplexLogarithmRemainder.normSq_code]
    simp only [ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ipra_simps
    ring
  exact le_congr (congrMul (.eqRefl _) e).eqSymm (by ipra_ring) (le_refl ((B*B)*(A*A)))

private theorem raised_power (f : PR 2) (t N R y allowance : PTm n)
    (hf : Γ ⊢[PRAAx] input f R y)
    (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N R y)) :
    Γ ⊢[PRAAx] distanceBounded (power (embed (raisedCapWith f t N R y allowance)) N) (point f t (succ N) N R y)
      (volumeBudget N R allowance) (unit t) := by
  let M := majorant (succ N) R+allowance
  let q := point f t (succ N) one R y
  let increment := embed (fraction allowance (unit t))
  let c := embed (raisedCapWith f t N R y allowance)
  have real := real_sample_at (expF f) (singleData N R y) t hr
  have qr : Γ ⊢[PRAAx] q ≐ embed (fstT q) :=
    (GaussianTranslatedNonconstant.recode_eq _ real.andE₁).eqSymm.eqTrans (axis_roundtrip _ real.andE₂)
  have ce : Γ ⊢[PRAAx] c ≐ qadd q increment := (embed_add _ _).eqTrans
    (GaussianRationalSyntheticDivision.qadd_congr qr.eqSymm (.eqRefl _))
  have hd := fraction_bounded (Γ := Γ) allowance (unit t) (unit_positive t)
  have hq := point_bound f t (succ N) one R y hf (Common.one_le_succ N)
  have hdelta := bounded_radius_mono_den (le_refl one) (unit_positive t) hd
  have hc : Γ ⊢[PRAAx] bounded c M one := bound_congr ce.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ (le_refl one) hq hdelta)
  have cd : Γ ⊢[PRAAx] distanceBounded c q allowance (unit t) :=
    bound_congr (GaussianRationalSyntheticDivision.qadd_sub_cancel q increment (embed_canonical (fraction allowance (unit t)))).eqSymm
      (.eqRefl _) (.eqRefl _) hd |> GaussianRationalDistanceOrder.distance_congr ce.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
  have qc := GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (unit_positive t) cd
  exact GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ (unit_positive t)
    (prefix_error f t (succ N) N R y c M allowance hf hc qc (le_succ_self N))

/-- A single observed Gram table and its paid column caps bound the same determinant.
The table may be generated afresh at this precision. -/
theorem finite_covolume_of_column_caps (f : PR 2) (w : PTm 2) (t A b N x R y allowance : PTm n)
    (hf : Γ ⊢[PRAAx] input f R y) (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N R y))
    (hc : Γ ⊢[PRAAx] columnCaps w A b N x (raisedCapWith f t N R y allowance)) :
    Γ ⊢[PRAAx] upper (fstT (scalarDet (weightedGram w A b N x) N)) (fstT (point f t (succ N) N R y))
      (volumeBudget N R allowance) (unit t) := by
  let r := raisedCapWith f t N R y allowance
  have bound := weighted_gram_hadamard w A b N x r hc
  have read := (congrFst (RationalScalarPowerGaussianEmbedding.power_embedding (Γ := Γ) r N).eqSymm).eqTrans
    ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
      (RationalScalarPowerGaussianEmbedding.power_canonical r N)))
  have ord := RationalArgmin.rationalLE_congr (.eqRefl _) read.eqSymm bound
  have dist := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ (unit_positive t)
    (raised_power f t N R y allowance hf hr))
  exact upper_order_left _ _ _ _ _ ord dist

private theorem covolume_at (f : PR 2) (w : PTm 2) (p q A b N x R y : PTm n)
    (hf : Γ ⊢[PRAAx] input f R y) (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N R y))
    (hc : Γ ⊢[PRAAx] namedColumnCaps f w A b N x R y) :
    Γ ⊢[PRAAx] upper (fstT (ap2 constantF p (scalarDet (weightedGram w A b N x) N)))
      (fstT (ap2 (expF f) q (volumeData N R y))) (unit p+unit q) (unit p*unit q) := by
  let a := fstT (ap2 constantF p (scalarDet (weightedGram w A b N x) N))
  let v := volumeData N R y
  let z := fstT (ap2 (expF f) q v)
  let C := volumeBudget N R two
  let t := precision a z (unit p*unit q) (C+one)
  have bound := upper_congr (congrFst (constant_at (Γ := Γ) p _)).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (finite_covolume_of_column_caps f w t A b N x R y two hf hr (raised_caps f w t A b N x R y hc))
  have reg := GaussianRadiusExponentialName.name_regular _ _ _ (stage_input f (succ N) N R y hf (le_succ_self N))
  have htq := positive_product (Γ := Γ) _ _ (unit_positive t) (unit_positive q)
  have rate := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ htq
    (GaussianNameEquivalence.point_at (expF f) v t q reg))
  have total := upper_triangle _ _ _ _ _ _ _ bound rate
  have slack : Γ ⊢[PRAAx] upperSlack a z (unit p+unit q) (unit p*unit q) (C+one) t := by
    apply RationalValueBounds.upper_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive t) htq) total
    exact le_of_eq_add (d := unit q*unit q*unit t*unit t*unit t) (by ipra_ring)
  exact remove_upper_slack _ _ _ _ _ slack

/-- The real column inequalities at the source exponent imply the original exponential covolume bound. -/
theorem weighted_gram_named_covolume (f : PR 2) (w : PTm 2) (A b N x R y : PTm n)
    (hf : Γ ⊢[PRAAx] input f R y) (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N R y))
    (hc : Γ ⊢[PRAAx] namedColumnCaps f w A b N x R y) :
    Γ ⊢[PRAAx] realOrder constantF (expF f) (scalarDet (weightedGram w A b N x) N) (volumeData N R y) := by
  refine .allI (.allI ?_)
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  have f' : Δ ⊢[PRAAx] input f (sh R) (sh y) := by
    simpa [Δ, sh, Fm.shift, Syn.shift] using hf.shift.shift
  have r' : Δ ⊢[PRAAx] realSamples (expF f) (singleData (sh N) (sh R) (sh y)) := by
    simpa [Δ, sh, Fm.shift, Syn.shift, subst_singleData] using hr.shift.shift
  have c' : Δ ⊢[PRAAx] namedColumnCaps f w (sh A) (sh b) (sh N) (sh x) (sh R) (sh y) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_namedColumnCaps] using hc.shift.shift
  simpa only [Δ, sh, Syn.shift, subst_scalarDet, subst_weightedGram, subst_volumeData] using
    covolume_at f w (var 1) (var 0) (sh A) (sh b) (sh N) (sh x) (sh R) (sh y) f' r' c'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramNamedCovolume
