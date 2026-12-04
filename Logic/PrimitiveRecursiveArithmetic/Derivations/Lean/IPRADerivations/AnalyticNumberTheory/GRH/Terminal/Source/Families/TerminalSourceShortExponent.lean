import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortCovolume
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderEnvelope

/-!
# The signed loss comparison for the original shortness exponent

Here `remainder` is already multiplied by the chain length `D.m`,
`gain` is the original nonsplit-prime sum before its two deductions, and
`projection` is the original excess `D.x ^ 99`. The two exponent
numerators use the formulas in `New.span_short_integralRamified_eq_top`.
The sole comparison is the source scale bound on the archimedean loss.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortExponent

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceShortCovolume (sourceIntermediateCaps source_covolume_of_intermediate_exponent)
open TerminalSourceShortNorm (stackedRows)
open TerminalWeightedGramNamedCovolume (volumeData)
open TerminalRowWeightedGram (weightedGram)
open GaussianScalarDeterminant (scalarDet)
open RationalArgmin (rationalLE)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalGaussianEmbedding (embed)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianRadiusExponentialName (input)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gainBudget (gain err b : ZT n) : ZT n := gain-err-b

def intermediate (main remainder gain err projection : ZT n) : ZT n :=
  main-remainder+gain+gain+err+err+projection

def final (main remainder gain err b loss : ZT n) : ZT n :=
  main-remainder+loss+gainBudget gain err b+gainBudget gain err b

def lossCost (err b projection : ZT n) : ZT n := projection+err+err+err+err+b+b

/-- The original scale bound absorbs the error with no hypotheses on the signs of the exponents. -/
theorem cleared_exponent_order (main remainder gain err b projection loss : ZT n)
    (h : Γ ⊢[PRAAx] zle (lossCost err b projection) loss) :
    Γ ⊢[PRAAx] zle (intermediate main remainder gain err projection) (final main remainder gain err b loss) := by
  have e := zle_toZ h
  apply zle_of_toZ (PolynomialBisection.slack (lossCost err b projection) loss)
  simp only [intermediate, final, gainBudget, lossCost, PolynomialBisection.slack, ZT.toZ_add, ZT.toZ_sub] at e ⊢
  linear_combination e

/-- Read the same comparison of the two real exponents at their common positive denominator. -/
theorem exponent_order (main remainder gain err b projection loss : ZT n) (D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] zle (lossCost err b projection) loss) :
    Γ ⊢[PRAAx] rationalLE (normalize (intermediate main remainder gain err projection) D)
      (normalize (final main remainder gain err b loss) D) :=
  RationalArithmetic.order_of_representations _ _ _ _ D D
    (normalize_preserves_value _ D hD) (normalize_preserves_value _ D hD) hD hD
    (PolynomialBisection.zle_congr (by simp only [ZT.toZ_mul]; ring) (by simp only [ZT.toZ_mul]; ring)
      (PolynomialBisection.zle_scale D (cleared_exponent_order main remainder gain err b projection loss h)))

private theorem constant_name_real (q : PTm n) : Γ ⊢[PRAAx] realSamples constantF (embed q) := by
  refine .allI ?_
  have read := GaussianGammaCanonicalExponent.constant_at (Γ := Γ.map Fm.shift) (var 0) (embed (Syn.shift q))
  simpa only [realSamples, Syn.shift, RationalGaussianEmbedding.subst_embed] using
    Prf.andI (GaussianRationalHorner.canonical_congr read (RationalGaussianEmbedding.embed_canonical _))
      (RationalGaussianEmbedding.axis_congr read.eqSymm (RationalGaussianEmbedding.embed_axis _))

private theorem constant_name_order (u v : PTm n) (h : Γ ⊢[PRAAx] rationalLE u v) :
    Γ ⊢[PRAAx] realOrder constantF constantF (embed u) (embed v) := by
  refine .allI (.allI ?_)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let p : PTm (n+2) := var 1
  let q : PTm (n+2) := var 0
  let a := RationalArithmetic.recode (sh u)
  let b := RationalArithmetic.recode (sh v)
  have order : Δ ⊢[PRAAx] rationalLE (sh u) (sh v) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, RationalArgmin.subst_rationalLE] using h.shift.shift
  have left := RationalArithmetic.recode_equal (Γ := Δ) (sh u)
  have right := RationalArithmetic.recode_equal (Γ := Δ) (sh v)
  have mono := RationalArgmin.transitive (RationalArgmin.eq_le left) (RationalArgmin.transitive order (RationalArgmin.eq_le right.eqSymm))
  let up := GaussianCoefficientNameBounds.unit p
  let uq := GaussianCoefficientNameBounds.unit q
  have uB := RationalValueBounds.upper_of_order a b (up+uq) (up*uq) mono
  have left' : Δ ⊢[PRAAx] fstT (ap2 constantF p (embed (sh u))) ≐ a :=
    (congrFst (GaussianGammaCanonicalExponent.constant_at p _)).eqTrans (fst_pair _ _)
  have right' : Δ ⊢[PRAAx] fstT (ap2 constantF q (embed (sh v))) ≐ b :=
    (congrFst (GaussianGammaCanonicalExponent.constant_at q _)).eqTrans (fst_pair _ _)
  simpa only [Δ, sh, p, q, up, uq, Syn.shift, RationalGaussianEmbedding.subst_embed] using
    RationalValueBounds.upper_congr left'.eqSymm right'.eqSymm (.eqRefl _) (.eqRefl _) uB

/-- For exact source scalar data, the original loss inequality is enough to use
shortness before absorption in the covolume comparison for the same selected columns. -/
theorem source_covolume_of_cleared_loss (F X c b N k D : PTm n) (main remainder gain err bNum projection loss : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle (lossCost err bNum projection) loss)
    (caps : let y := embed (normalize (intermediate main remainder gain err projection) D)
      Γ ⊢[PRAAx] sourceIntermediateCaps constantF F X c b N k (GaussianNameBounds.U constantF y) y) :
    let u := embed (normalize (final main remainder gain err bNum loss) D)
    let covolume := scalarDet (weightedGram (one : PTm 2) (stackedRows F X c b N k) (b*c) k zero) k
    Γ ⊢[PRAAx] (covolume ≐ embed (fstT covolume)) ⋏ (rationalLE (natCode zero) (fstT covolume) ⋏
      realOrder constantF (expF constantF) covolume (volumeData k (GaussianNameBounds.U constantF u) u)) := by
  intro u covolume
  let v := embed (normalize (intermediate main remainder gain err projection) D)
  have get_input (q : PTm n) : Γ ⊢[PRAAx] input constantF (GaussianNameBounds.U constantF q) q :=
    GaussianGammaFiniteApproximantName.exponential_input _ _ (GaussianGammaCanonicalExponent.constant_regular _)
  exact source_covolume_of_intermediate_exponent constantF constantF F X c b N k _ u _ v hb hc
    (get_input u) (constant_name_real _) (get_input v) (constant_name_real _)
    (constant_name_order _ _ (exponent_order main remainder gain err bNum projection loss D hD h)) caps

/-- The source loss comparison with the error `allowance / B` left in the observations. -/
def lossEnvelope (err b projection loss : ZT n) (allowance B D : PTm n) : Fm PTm n :=
  zle (lossCost err b projection*ZT.ofNat B) (loss*ZT.ofNat B+ZT.ofNat (allowance*D))

/-- A finite source loss error transfers to the exponents with the same allowance. -/
theorem exponent_upper (main remainder gain err b projection loss : ZT n) (allowance B D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] lossEnvelope err b projection loss allowance B D) :
    Γ ⊢[PRAAx] RationalValueBounds.upper (normalize (intermediate main remainder gain err projection) D)
      (normalize (final main remainder gain err b loss) D) allowance B := by
  let before := intermediate main remainder gain err projection
  let after := final main remainder gain err b loss
  let lhs := lossCost err b projection*ZT.ofNat B
  let rhs := loss*ZT.ofNat B+ZT.ofNat (allowance*D)
  have e := zle_toZ (show Γ ⊢[PRAAx] zle lhs rhs from h)
  apply RationalRepresentedUpper.from_signed _ _ before after D D allowance B hD hD
    (normalize_preserves_value _ D hD) (normalize_preserves_value _ D hD)
  apply zle_of_toZ (D*PolynomialBisection.slack lhs rhs)
  simp only [before, after, lhs, rhs, intermediate, final, gainBudget, lossCost, PolynomialBisection.slack,
    RationalRepresentedUpper.left, RationalRepresentedUpper.right, ZT.toZ_mul, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat,
    Q.mk_mul, map_mul] at e ⊢
  linear_combination Groth.ι (Q.mk Γ D) * e

private theorem normalized_real_observation (a : ZT n) (D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx] fstT (embed (normalize a D)) ≐ normalize a D :=
  (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed _ _ hD))

/-- Read the original exponents from arbitrarily refined source observations. The common
positive denominator can vary with precision. The source loss estimate need only hold
within a fixed budget times the unit error at that same precision. -/
theorem observed_exponent_order (f g : PR 2) (x y allowance : PTm n)
    (main remainder gain err b projection loss : ZT (n+1)) (D : PTm (n+1))
    (hf : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f x)
    (hg : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN g y)
    (den : Γ.map Fm.shift ⊢[PRAAx] le one D)
    (before : Γ.map Fm.shift ⊢[PRAAx]
      ap2 f (var 0) (Syn.shift x) ≐ embed (normalize (intermediate main remainder gain err projection) D))
    (after : Γ.map Fm.shift ⊢[PRAAx]
      ap2 g (var 0) (Syn.shift y) ≐ embed (normalize (final main remainder gain err b loss) D))
    (h : Γ.map Fm.shift ⊢[PRAAx] lossEnvelope err b projection loss (Syn.shift allowance)
      (GaussianCoefficientNameBounds.unit (var 0)) D) :
    Γ ⊢[PRAAx] realOrder f g x y := by
  apply GaussianNamedRealOrderEnvelope.order_from_envelope f g x y allowance hf hg
  refine .allI ?_
  have b := (congrFst before).eqTrans (normalized_real_observation _ D den)
  have a := (congrFst after).eqTrans (normalized_real_observation _ D den)
  exact RationalValueBounds.upper_congr b.eqSymm a.eqSymm (.eqRefl _) (.eqRefl _)
    (exponent_upper main remainder gain err _ projection loss (Syn.shift allowance) _ D den h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortExponent
