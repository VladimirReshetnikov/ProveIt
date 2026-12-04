import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectedCovolume
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectionScale
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortExponent

/-!
# The source covolume at its native scale and final exponent

Use the literal integer powers of the original scale for the class and
projection charges. At each precision, read the chain exponential's
argument and the final argument at a common positive denominator. The
actual named addition inserts the exact projection numerator at that
denominator, so the original signed loss estimate supplies the final
exponent comparison.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceNativeProjectedCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceProjectedCovolume (finiteChainCaps source_projected_observed_covolume)
open TerminalSourceProjectedCoordinateVariation (projectionObserverF projectionObserverData projectionPacketBounds
  projectionPacketDistances)
open TerminalSourceShortObserver (tables rowData sourceClock)
open TerminalSourceShortExponent (intermediate final lossEnvelope observed_exponent_order)
open TerminalSourceProjectionScale (powerData projection_budget_at_native_scale scale_power_at_native)
open TerminalRowGramVariation (entriesBounded)
open TerminalWeightedGramNamedCovolume (volumeData)
open GaussianCoefficientNameBounds (unit)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open GaussianNamedPositiveExponentialOrder (realOrder constant_positive)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianRadiusExponentialName (input data nameF)
open GaussianPositiveRationalLogarithm (logF)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianNameArithmetic (addF addData add_fast subst_addData)
open GaussianNameEquivalence (cross_refl)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalGaussianEmbedding (embed embed_congr)
open RationalArithmetic (add)
open GaussianRationalSyntheticDivision (qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "logData" => GaussianPositiveRationalLogarithm.data
local notation "logRadius" => GaussianPositiveRationalLogarithm.radius
local notation "unitWeight" => (one : PTm 2)

private theorem constant_natural_real (X : PTm n) : Γ ⊢[PRAAx] realSamples constantF (naturalPoint X) := by
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let x := Syn.shift X
  have p := GaussianPositiveRealArithmetic.positive_natural (Γ := Δ) x
  have e := constant_at (Γ := Δ) (var 0) (naturalPoint x)
  have h : Δ ⊢[PRAAx] GaussianRationalHorner.canonical (naturalPoint x) :=
    GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)
  simpa only [realSamples, Δ, x, Syn.shift, subst_naturalPoint] using Prf.andI
    (GaussianRationalHorner.canonical_congr e h) (RationalGaussianEmbedding.axis_congr e.eqSymm p.andE₁)

private theorem add_normalized_natural (t D : PTm n) (a b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (t*D)+a) b) :
    Γ ⊢[PRAAx] add (natCode t) (normalize a D) ≐ normalize b D := by
  have hs := RationalRepresentations.represents_add (natCode t) (normalize a D) (ZT.ofNat t) a one D
    (natCode_represents (Γ := Γ) t) (normalize_preserves_value a D hD)
  have numerator : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat t*ZT.ofNat D+a*ZT.ofNat one) b := by
    have h := ZT.toZ_eq e
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul] at h
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
    ipra_simps
    simpa only [_root_.zero_add, _root_.mul_one] using h
  have sum := GaussianRationalHorner.scalar_congr (.eqRefl _) numerator (one_mul D) hs
  have bRep := normalize_preserves_value b D hD
  apply RationalFiniteSum.canonical_equal _ _ b b D D (RationalArithmetic.add_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hD) sum bRep hD hD
  apply ZT.derive
  rfl

/-- At the actual addition clock, the literal projection charge contributes
`natX^99 * D` to the source exponent numerator. -/
theorem charged_exponent_sample_at (g : PR 2) (p X y D : PTm n) (main remainder gain err : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (read : Γ ⊢[PRAAx] ap2 g (GaussianFastValueCut.exponent two p) y ≐
      embed (normalize (intermediate main remainder gain err (ZT.ofNat zero)) D)) :
    Γ ⊢[PRAAx] ap2 (addF constantF g) p (addData (naturalPoint (pw X (num 99))) y) ≐
      embed (normalize (intermediate main remainder gain err (ZT.ofNat (pw X (num 99)*D))) D) := by
  let t := pw X (num 99)
  let a := intermediate main remainder gain err (ZT.ofNat zero)
  let b := intermediate main remainder gain err (ZT.ofNat (t*D))
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (t*D)+a) b := by
    apply ZT.derive
    simp only [a, b, intermediate, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_ofNat]
    ipra_simps
    ring
  have mass := add_normalized_natural t D a b hD e
  have fixed := (constant_at (Γ := Γ) (GaussianFastValueCut.exponent two p) (naturalPoint t)).eqTrans
    (GaussianExponentialRealPartMajorant.embed_natural t).eqSymm
  apply (GaussianExponentialReference.add_sample constantF g (naturalPoint t) y p).eqTrans
  exact (qadd_congr fixed read).eqTrans
    ((RationalGaussianEmbedding.embed_add (natCode t) (normalize a D)).eqSymm.eqTrans (embed_congr mass))

/-- The original finite loss estimate gives the named comparison at the
literal projection scale, through its computed addition sample. -/
theorem named_absorption_at_native_scale (g f : PR 2) (X y z allowance : PTm n)
    (main remainder gain err b loss : ZT (n+1)) (D : PTm (n+1))
    (hg : Γ ⊢[PRAAx] pointCN g y) (hf : Γ ⊢[PRAAx] pointCN f z)
    (den : Γ.map Fm.shift ⊢[PRAAx] le one D)
    (chain : Γ.map Fm.shift ⊢[PRAAx] ap2 g (GaussianFastValueCut.exponent two (var 0)) (Syn.shift y) ≐
      embed (normalize (intermediate main remainder gain err (ZT.ofNat zero)) D))
    (target : Γ.map Fm.shift ⊢[PRAAx] ap2 f (var 0) (Syn.shift z) ≐
      embed (normalize (final main remainder gain err b loss) D))
    (lossBound : Γ.map Fm.shift ⊢[PRAAx] lossEnvelope err b (ZT.ofNat (pw (Syn.shift X) (num 99)*D)) loss
      (Syn.shift allowance) (unit (var 0)) D) :
    Γ ⊢[PRAAx] realOrder (addF constantF g) f (addData (naturalPoint (pw X (num 99))) y) z := by
  let C := naturalPoint (pw X (num 99))
  let pr := ZT.ofNat (pw (Syn.shift X) (num 99)*D)
  have nc := add_fast constantF g C y (constant_regular _) hg
  apply observed_exponent_order (addF constantF g) f (addData C y) z allowance
    main remainder gain err b pr loss D nc hf den _ target lossBound
  simpa only [C, pr, Syn.shift, subst_addData, subst_naturalPoint, pw, subst_ap2, PTm.subst_num] using
    charged_exponent_sample_at g (var 0) (Syn.shift X) (Syn.shift y) D main remainder gain err den chain

/-- Original projected covolume with the native class and projection scales,
the named group bound at `x^32`, and the original scalar loss observations. -/
theorem source_projected_covolume_at_native_scale (a g f : PR 2)
    (F c b N k q S R A B z radius y E X G finalRadius finalData allowance : PTm n)
    (main remainder gain err bNum loss : ZT (n+1)) (D : PTm (n+1))
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hq : Γ ⊢[PRAAx] le one q) (hG : Γ ⊢[PRAAx] le one G) (divides : Γ ⊢[PRAAx] dvd q G)
    (hX : Γ ⊢[PRAAx] le two X) (hf : Γ ⊢[PRAAx] entriesBounded F b N S)
    (hg : Γ ⊢[PRAAx] input g radius y) (gr : Γ ⊢[PRAAx] realSamples g y)
    (groupBound : Γ ⊢[PRAAx] realOrder logF (expF logF) (logData G one)
      (powerData (num 32) (logRadius X one) (logData X one)))
    (count : let C := naturalPoint (pw X (num 30))
        Γ ⊢[PRAAx] realOrder constantF (nameF constantF) (naturalPoint c)
          (data (GaussianNameBounds.U constantF C) C))
    (finalInput : Γ ⊢[PRAAx] input f finalRadius finalData)
    (den : Γ.map Fm.shift ⊢[PRAAx] le one D)
    (chain : Γ.map Fm.shift ⊢[PRAAx] ap2 g (GaussianFastValueCut.exponent two (var 0)) (Syn.shift y) ≐
      embed (normalize (intermediate main remainder gain err (ZT.ofNat zero)) D))
    (target : Γ.map Fm.shift ⊢[PRAAx] ap2 f (var 0) (Syn.shift finalData) ≐
      embed (normalize (final main remainder gain err bNum loss) D))
    (lossBound : Γ.map Fm.shift ⊢[PRAAx] lossEnvelope err bNum (ZT.ofNat (pw (Syn.shift X) (num 99)*D)) loss
      (Syn.shift allowance) (unit (var 0)) D)
    (bound : Γ.map Fm.shift ⊢[PRAAx] projectionPacketBounds (ap2 a (var 0) (Syn.shift z))
      (Syn.shift c) (Syn.shift N) (Syn.shift k) (Syn.shift q) (Syn.shift R))
    (error : (Γ.map Fm.shift).map Fm.shift ⊢[PRAAx] projectionPacketDistances
      (ap2 a (var 1) (Syn.shift (Syn.shift z))) (ap2 a (var 0) (Syn.shift (Syn.shift z)))
      (Syn.shift (Syn.shift c)) (Syn.shift (Syn.shift N)) (Syn.shift (Syn.shift k)) (Syn.shift (Syn.shift q))
      (Syn.shift (Syn.shift A)*(unit (var 1)+unit (var 0))) (Syn.shift (Syn.shift B)*(unit (var 1)+unit (var 0)))
      (unit (var 1)*unit (var 0)))
    (finite : Γ ⊢[PRAAx] finiteChainCaps a g F c b N k q
      (sourceClock b c N k S (q*(R*q)) (q*(A*q+R*B))) z radius y E) :
    let a' := projectionObserverF a
    let z' := projectionObserverData c N k q z
    let d := TerminalWeightedGramObserver.data (b*c) k zero
      (sourceClock b c N k S (q*(R*q)) (q*(A*q+R*B))) (rowData F c b N k z')
    Γ ⊢[PRAAx] realSamples (TerminalWeightedGramObserver.nameF (tables a') unitWeight) d ⋏
      realOrder (TerminalWeightedGramObserver.nameF (tables a') unitWeight) (expF f) d (volumeData k finalRadius finalData) := by
  intro a' z' d
  let C := naturalPoint (pw X (num 30))
  let U := naturalPoint (pw X (num 99))
  have logSource : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source X one :=
    .andI (le_trans (Common.one_le_succ one) hX) (le_refl one)
  have groupRead := scale_power_at_native logF X (num 32) (logRadius X one) (logData X one)
    (GaussianPositiveRationalLogarithm.exponential_input X one logSource)
    (GaussianPositiveRationalLogarithm.exponential_fraction X one logSource)
  have logRegular := GaussianPositiveRationalLogarithm.name_regular G one (.andI hG (le_refl one))
  have nativeBound := GaussianNamedRealOrderTransport.transport logF logF (expF logF) constantF
    (logData G one) (logData G one) (powerData (num 32) (logRadius X one) (logData X one))
    (naturalPoint (pw X (num 32))) (cross_refl _ _ logRegular) groupRead groupBound
  have budget := projection_budget_at_native_scale X G hX hG nativeBound
  have classInput : Γ ⊢[PRAAx] input constantF (GaussianNameBounds.U constantF C) C :=
    GaussianGammaFiniteApproximantName.exponential_input _ _ (constant_regular _)
  have classPositive := constant_positive (Γ := Γ) C (GaussianPositiveRealArithmetic.positive_natural _)
  have finalReal : Γ ⊢[PRAAx] realSamples f finalData := by
    refine .allI ?_
    exact .andI (GaussianRationalHorner.canonical_congr target (RationalGaussianEmbedding.embed_canonical _))
      (RationalGaussianEmbedding.axis_congr target.eqSymm (RationalGaussianEmbedding.embed_axis _))
  have absorb := named_absorption_at_native_scale g f X y finalData allowance main remainder gain err bNum loss D
    hg.andE₁ finalInput.andE₁ den chain target lossBound
  exact source_projected_observed_covolume a g constantF constantF f F c b N k q S R A B z radius y E U G
    (GaussianNameBounds.U constantF C) C finalRadius finalData hb hc hq hG divides hf hg gr
    (constant_regular _) (constant_natural_real _) classInput (constant_natural_real _) classPositive count
    budget finalInput finalReal absorb bound error finite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceNativeProjectedCovolume
