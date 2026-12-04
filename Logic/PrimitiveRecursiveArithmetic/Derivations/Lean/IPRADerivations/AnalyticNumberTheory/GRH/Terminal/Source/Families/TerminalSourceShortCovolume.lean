import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramHadamardReal
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedExponentialRealOrder
import IPRADerivations.Analysis.Euler.VerticalBounds.Integrands.GaussianEulerVerticalRealSamples
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.Endpoints.Order.GaussianEulerPowerChartTimeOrder

/-!
# The upper covolume of the actual short filling columns

The source metric and the weighted Hadamard matrix have the same finite
observations. The column estimates may be supplied at the exponent used
in the source shortness argument before absorption of its metric loss.
Named real order transfers them to the final exponent. The determinant
is then bounded at that final exponent times the number of columns.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalSourceShortNorm (stackedRows sourceShortNorm subst_sourceShortNorm sourceNamedNormCaps
  named_column_caps_of_source_short_norm)
open TerminalWeightedGramNamedCovolume (singleData volumeData weighted_gram_named_covolume)
open TerminalRowWeightedGram (weightedGram)
open TerminalRowGramHadamardReal (weighted_gram_real_nonnegative)
open GaussianScalarDeterminant (scalarDet)
open GaussianRadiusExponentialName (input nameF data subst_data)
open GaussianBoundedIntegerExponentialStages (expF scaledF stageData radius)
open GaussianNamedPositiveExponentialOrder (realOrder subst_realOrder)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at)
open GaussianGammaCanonicalExponent (constantF)
open RationalGaussianEmbedding (embed subst_embed)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_refl)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianExponentialRadiusIndependence (independent_radii_proper)
open RationalArgmin (rationalLE)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

private theorem real_unit_input (f : PR 2) (E y : PTm n) (h : Γ ⊢[PRAAx] realSamples f y) :
    Γ ⊢[PRAAx] realSamples (scaledF f) (stageData E one y) := by
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let p : PTm (n+1) := var 0
  have hs : Δ ⊢[PRAAx] realSamples f (Syn.shift y) := by simpa [Δ, Fm.shift, Syn.shift] using h.shift
  have re := real_sample_at f (Syn.shift y) (GaussianNamedNaturalScale.clock p (Syn.shift E)) hs
  have read := (GaussianNamedNaturalScale.sample_one (Γ := Δ) f p (Syn.shift E) (Syn.shift y)).eqTrans
    (GaussianExponentialReference.recode_fixed _ re.andE₁)
  have result := Prf.andI (GaussianRationalHorner.canonical_congr read re.andE₁)
    (RationalGaussianEmbedding.axis_congr read.eqSymm re.andE₂)
  simpa only [Δ, p, realSamples, Syn.shift, scaledF, GaussianBoundedIntegerExponentialStages.subst_stageData,
    GaussianNamedNaturalScale.sample, GaussianNamedNaturalScale.subst_data, stageData, one, PTm.subst_succ, PTm.subst_zero] using result

/-- Real observations of the original exponent suffice for the actual unit-exponential observations. -/
theorem real_unit_exponential (f : PR 2) (k R y : PTm n) (h : Γ ⊢[PRAAx] realSamples f y) :
    Γ ⊢[PRAAx] realSamples (expF f) (singleData k R y) :=
  GaussianEulerVerticalRealSamples.original_exponential_real_samples (scaledF f) (radius (succ k) R)
    (stageData (succ k) one y) (real_unit_input f (succ k) y h)

private theorem unit_exponential_cross (f : PR 2) (k R y : PTm n) (hf : Γ ⊢[PRAAx] input f R y) :
    Γ ⊢[PRAAx] crossEquivalent (nameF f) (expF f) (data R y) (singleData k R y) := by
  let E := succ k
  have stage := GaussianNamedNaturalScale.exponential_input f E one R y hf (Common.one_le_succ k)
  have unit := GaussianNamedNaturalScale.one_cross f E R y hf
  exact independent_radii_proper f (scaledF f) R (radius E R) y (stageData E one y) hf stage
    (cross_symm _ _ _ _ unit)

/-- A norm cap before the shortness proof absorbs its final archimedean error. -/
def sourceIntermediateCaps (g : PR 2) (F X c b N k S z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift k) ⟶ realOrder constantF (nameF g)
    (embed (sourceShortNorm (Syn.shift F) (Syn.shift X) (Syn.shift c) (Syn.shift b)
      (Syn.shift N) (Syn.shift k) (var 0))) (data (Syn.shift S) (Syn.shift z)))

ipra_subst sourceIntermediateCaps [subst_lt, subst_realOrder, subst_embed, subst_sourceShortNorm, subst_data,
  Syn.subst_shift, Syn.shift_subst, Syn.subst_var]

private theorem source_caps_of_exponential_order (f g : PR 2) (F X c b N k R y S z : PTm n)
    (hc : Γ ⊢[PRAAx] sourceIntermediateCaps g F X c b N k S z)
    (ho : Γ ⊢[PRAAx] realOrder (nameF g) (expF f) (data S z) (singleData k R y)) :
    Γ ⊢[PRAAx] sourceNamedNormCaps f F X c b N k R y := by
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let Δ := lt (var 0) (sh k) :: Γ.map Fm.shift
  let norm := embed (sourceShortNorm (sh F) (sh X) (sh c) (sh b) (sh N) (sh k) (var 0))
  have hc' : Δ ⊢[PRAAx] sourceIntermediateCaps g (sh F) (sh X) (sh c) (sh b) (sh N) (sh k) (sh S) (sh z) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_sourceIntermediateCaps] using hc.shift.wk (ψ := lt (var 0) (sh k))
  have bound : Δ ⊢[PRAAx] lt (var 0) (sh k) ⟶ realOrder constantF (nameF g) norm (data (sh S) (sh z)) := by
    ipra_simpa_inst [sourceIntermediateCaps, norm, Fm.subst_imp, subst_lt, subst_realOrder,
      subst_embed, subst_sourceShortNorm, subst_data] using hc'.allE (var 0)
  have comp : Δ ⊢[PRAAx] realOrder (nameF g) (expF f) (data (sh S) (sh z)) (singleData (sh k) (sh R) (sh y)) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realOrder, subst_data, TerminalWeightedGramNamedCovolume.subst_singleData]
      using ho.shift.wk (ψ := lt (var 0) (sh k))
  exact order_trans _ _ _ _ _ _ (.impE bound Prf.hyp0) comp

/-- The original Weyl norm estimates at the final source exponent bound the real nonnegative covolume. -/
theorem source_covolume (f : PR 2) (F X c b N k R y : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hf : Γ ⊢[PRAAx] input f R y) (hr : Γ ⊢[PRAAx] realSamples f y)
    (caps : Γ ⊢[PRAAx] sourceNamedNormCaps f F X c b N k R y) :
    let D := scalarDet (weightedGram unitWeight (stackedRows F X c b N k) (b*c) k zero) k
    Γ ⊢[PRAAx] (D ≐ embed (fstT D)) ⋏ (rationalLE (natCode zero) (fstT D) ⋏
      realOrder constantF (expF f) D (volumeData k R y)) := by
  intro D
  have rows := GaussianRationalHorner.positive_product _ _ hb hc
  have real := weighted_gram_real_nonnegative unitWeight (stackedRows F X c b N k) (b*c) k zero rows
  exact .andI real.andE₁ (.andI real.andE₂
    (weighted_gram_named_covolume f unitWeight _ _ k zero R y hf (real_unit_exponential f k R y hr)
      (named_column_caps_of_source_short_norm f F X c b N k R y hb caps)))

/-- The unchanged class metric may use the intermediate shortness exponent. A signed comparison
of the two real exponents suffices, with no strictness or finite exact cap premise. -/
theorem source_covolume_of_intermediate_exponent (f g : PR 2) (F X c b N k R y S z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hf : Γ ⊢[PRAAx] input f R y) (hr : Γ ⊢[PRAAx] realSamples f y)
    (hg : Γ ⊢[PRAAx] input g S z) (ht : Γ ⊢[PRAAx] realSamples g z)
    (cmp : Γ ⊢[PRAAx] realOrder g f z y) (caps : Γ ⊢[PRAAx] sourceIntermediateCaps g F X c b N k S z) :
    let D := scalarDet (weightedGram unitWeight (stackedRows F X c b N k) (b*c) k zero) k
    Γ ⊢[PRAAx] (D ≐ embed (fstT D)) ⋏ (rationalLE (natCode zero) (fstT D) ⋏
      realOrder constantF (expF f) D (volumeData k R y)) := by
  intro D
  have order := GaussianNamedExponentialRealOrder.exponential_order g f S R z y hg hf ht hr cmp
  have same := cross_refl _ _ (GaussianRadiusExponentialName.name_regular g S z hg)
  have lifted := GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _ same (unit_exponential_cross f k R y hf) order
  exact source_covolume f F X c b N k R y hb hc hf hr
    (source_caps_of_exponential_order f g F X c b N k R y S z caps lifted)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortCovolume
